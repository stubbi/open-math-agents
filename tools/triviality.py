#!/usr/bin/env python3
"""Triviality certificates: does a fixed battery of one-line tactics already prove a statement?

A statement of an open problem that reflexivity, unfolding its own definition or `decide` closes says nothing that
needs a proof: it is vacuous (`∀ n, a n = a n`), restates its definition, or only checks a finite table copied from the
source. Thousands of review reports say exactly that, one statement at a time, each waiting for two confirmations.
This tool asks Lean instead. For a statement it compiles the statement followed by one theorem per battery tactic and
reads which of them were proved without `sorryAx`. Every tactic that closes the statement is a *certificate*: the
proof file `triviality.py certificate` prints is an ordinary submission, so tools/check.sh accepts it or not like any
other proof. Nothing here is a new judge: the kernel decides, and anyone can run it again.

  triviality.py battery                      the battery (id, tier, tactic), as JSON
  triviality.py probe FILE... [--fc DIR]     probe statements/<id>.lean files; one JSON line each
  triviality.py source FILE...               the Lean file `probe` compiles (to read it, or to run it yourself)
  triviality.py certificate FILE TACTIC_ID   the proofs/<id>.lean a certificate stands for
  triviality.py scan DIR --out FILE.jsonl    probe every statement of DIR that FILE.jsonl does not answer yet
                                             (resumable; --ids FILE: those, in that order; --budget SECONDS,
                                             --shard I/N, --batch N statements per Lean process)
  triviality.py report FILE.jsonl            counts by tier, and by review verdict with --reviews content/;
                                             --positives lists the closed statements instead (tab-separated:
                                             id, tier, tactic id, review verdict), strongest tier first

Tiers, strongest evidence first (a statement is reported under the first tier that closes it):
  vacuous       true by logic alone, whatever its symbols mean: syntactic reflexivity, `True`, the hypothesis is the
                goal, a propositional tautology. No definition is unfolded and no lemma is used.
  definitional  true once the file's own definitions are unfolded, by case analysis, propositional logic, linear
                arithmetic or evaluation. No lemma about the mathematics is used: the statement restates how its
                objects were defined.
  decidable     settled by a general decision procedure or the simplifier (decide, omega, simp, norm_num, aesop,
                grind). For a problem listed as open this means a finite check or not the problem; a person should look.
A statement no tactic closes is not thereby faithful: the battery finds the statements that say nothing, not the ones
that say the wrong thing (a degenerate case, another question). Every positive carries its proof; there is no heuristic.

The probe is trusted code compiling an untrusted statement, like the statement check of tools/check.sh: run it where
that check runs (the sandbox). Nothing a statement prints can pose as a result: every probe theorem carries a random
name, and only the `#print axioms` lines of those names are read.
"""
import argparse, json, os, re, secrets, subprocess, sys, tempfile, time

BATTERY_VERSION = 1
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TIERS = ["vacuous", "definitional", "decidable"]
# (id, tier, tactic). {defs} is replaced by the definitions the statement file declares (local_definitions); a tactic
# that needs them is skipped for a file that has none. Order matters twice: the first tactic that closes a statement
# names its tier, and what the kernel runs without a heartbeat limit comes last, so a timeout loses no earlier answer.
# `repeat intro` (not `intros`): `intro` unfolds a definition to find the next binder (`def mainStatement := ∀ n, ...`).
# In parentheses: `repeat intro; t` would be `repeat (intro; t)`, which stops at the first binder where `t` fails.
# The vacuous tier may not compute: plain `rfl` and `tauto` also prove `a 3 = 11` by evaluating `a`, so it uses
# `with_reducible rfl` and `itauto`, which treats everything but the logical connectives as an opaque atom.
BATTERY = [
    ("refl", "vacuous", "(repeat intro); with_reducible rfl"),
    ("true", "vacuous", "(repeat intro); exact True.intro"),
    ("assumption", "vacuous", "(repeat intro); assumption"),
    ("itauto", "vacuous", "(repeat intro); itauto"),
    ("unfold", "definitional", "(repeat intro); simp only [{defs}]"),
    ("unfold_tauto", "definitional", "(repeat intro); simp only [{defs}] <;> tauto"),
    ("unfold_cases", "definitional", "(repeat intro); simp only [{defs}] <;> split_ifs <;> first | omega | tauto | rfl | decide"),
    ("unfold_decide", "definitional", "simp only [{defs}] <;> decide"),
    ("rfl", "decidable", "(repeat intro); rfl"),
    ("tauto", "decidable", "(repeat intro); tauto"),
    ("decide", "decidable", "decide"),
    ("omega", "decidable", "(repeat intro); omega"),
    ("simp", "decidable", "simp"),
    ("simp_defs", "decidable", "(repeat intro); simp [{defs}]"),
    ("simp_omega", "decidable", "(repeat intro); simp [{defs}] <;> omega"),
    ("simp_all", "decidable", "(repeat intro); simp_all [{defs}]"),
    ("norm_num", "decidable", "(repeat intro); norm_num [{defs}]"),
    ("aesop", "decidable", "aesop"),
    ("unfold_grind", "decidable", "(repeat intro); simp only [{defs}] <;> grind"),
    ("decide_kernel", "decidable", "decide +kernel"),
]
HEARTBEATS = 40000      # per probe theorem; Lean's default is 200000
REC_DEPTH = 2000
TIMEOUT = 240           # seconds for one statement's probe file, imports included
BATCH_TIMEOUT = 90      # more seconds for each further statement compiled in the same file

_NAME = r"[^\s:(){}\[\]\u2983\u2984,|]+"   # up to a space, a binder or the colon
_MODS = r"(?:(?:private|protected|noncomputable|partial|nonrec|unsafe)\s+)*"
_DECL = r"^[ \t]*(?:@\[[^\]\n]*\]\s*)?" + _MODS


def strip_comments(src):
    """The code without comments (-- and nested /- -/); string literals are kept. As tools/prooflen.py."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth:
            if src.startswith("-/", i): depth -= 1; i += 2
            else: i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"': j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


def local_definitions(code):
    """Names the file introduces with def or abbrev, in order, without duplicates.

    They are what `simp only [...]` unfolds: "restates its own definition" means true once these are unfolded."""
    names = []
    for m in re.finditer(_DECL + r"(?:def|abbrev)\s+(" + _NAME + r")", code, re.M):
        if m.group(1) not in names:
            names.append(m.group(1))
    return names


def statement_info(src, path=None):
    """{"ns", "decl", "defs", "batchable"} of a statement file; raises ValueError for anything else.

    A statement file opens `namespace OMA.S_<id>` and states `theorem main : ... := by sorry` (tools/lint.py)."""
    code = strip_comments(src)
    opened = re.findall(r"^[ \t]*namespace[ \t]+(\S+)[ \t]*$", code, re.M)
    ns = next((n for n in opened if re.fullmatch(r"OMA\.S_[A-Za-z0-9_]+", n)), None)
    if ns is None:
        raise ValueError("no `namespace OMA.S_<id>`")
    main = re.search(_DECL + r"theorem\s+main\b", code, re.M)
    if not main:
        raise ValueError("no `theorem main`")
    if path is not None:
        want = "OMA.S_" + re.sub(r"[^A-Za-z0-9]", "_", os.path.basename(path)[:-5])
        if ns != want:
            raise ValueError(f"namespace {ns} does not match the file name ({want})")
    defs = local_definitions(code)
    closed = re.findall(r"^[ \t]*end[ \t]+(\S+)[ \t]*$", code, re.M)
    first = re.search(r"^[ \t]*namespace[ \t]", code, re.M).start()
    last = [m.end() for m in re.finditer(r"^[ \t]*end[ \t]+\S+[ \t]*$", code, re.M)]
    outside = code[:first] + (code[last[-1]:] if last else "")
    # One namespace, opened once and closed, and nothing declared outside it: such a file can sit in a section of a
    # Lean process that other statements share (scan --batch). Anything else is probed alone. A statement can still
    # reach its neighbours (an instance, a simp attribute), which is why scan trusts a shared process only for "no
    # tactic closes it" and probes again, alone, whatever it closed.
    batchable = (opened == [ns] and closed == [ns]
                 and not re.search(_DECL + r"(?:def|abbrev|theorem|lemma|instance|structure|inductive|class|axiom|"
                                   r"opaque|notation|macro|syntax|elab|infix[lr]?|prefix|postfix|variable|universe|"
                                   r"attribute|section|end)\b", outside, re.M))
    return {"ns": ns, "decl": ns + ".main", "defs": defs, "batchable": batchable}


def tactics_for(defs):
    """The battery as (index, id, tier, tactic text) for a file with these definitions."""
    out = []
    for i, (tid, tier, tactic) in enumerate(BATTERY):
        if "{defs}" in tactic:
            if not defs:
                continue
            tactic = tactic.replace("{defs}", ", ".join(defs))
        out.append((i, tid, tier, tactic))
    return out


def probe_layout(items):
    """(the Lean file, {probe theorem name: (first line, last line)}) for [(source, info, nonce)].

    The file has the imports of all the statements once, then each statement followed by its probes: a theorem per
    battery tactic with its axiom report, inside the statement's namespace so that its definitions resolve by their
    short names. Theorem `_ok` is proved exactly when `main` exists. With several statements each one sits in a
    section of its own (callers pass only batchable ones). Lines are counted from 1, as Lean reports them."""
    imports, bodies = [], []
    for src, info, nonce in items:
        body = []
        for line in src.rstrip("\n").split("\n"):
            if re.match(r"\s*import\s+\S", line):
                if line.strip() not in imports:
                    imports.append(line.strip())
            else:
                body.append(line)
        bodies.append((body, info, nonce))
    lines, spans = imports + [""], {}

    def theorem(name, text):
        spans[name] = (len(lines) + 1, len(lines) + len(text) + 1)
        lines.extend(text + [f"#print axioms _root_.{name}"])

    for body, info, nonce in bodies:
        target = f"type_of% @_root_.{info['decl']}"
        if len(items) > 1:
            lines.append(f"section OMA_TRIV_{nonce}")
        lines.extend(body + ["", "-- triviality probe (tools/triviality.py): generated", f"namespace {info['ns']}"])
        theorem(f"OMA_TRIV_{nonce}_ok", [f"theorem _root_.OMA_TRIV_{nonce}_ok : ({target}) \u2192 True := fun _ => True.intro"])
        for i, _, _, tactic in tactics_for(info["defs"]):
            name = f"OMA_TRIV_{nonce}_{i}"
            theorem(name, [f"set_option maxHeartbeats {HEARTBEATS} in", f"set_option maxRecDepth {REC_DEPTH} in",
                           f"theorem _root_.{name} : {target} := by", f"  {tactic}"])
        lines.append(f"end {info['ns']}")
        if len(items) > 1:
            lines.append(f"end OMA_TRIV_{nonce}")
        lines.append("")
    return "\n".join(lines), spans


def probe_source(items):
    """The Lean file `probe` compiles for [(source, info, nonce)] (see probe_layout)."""
    return probe_layout(items)[0]


def read_results(log, nonce, spans):
    """{battery index or "ok": set of axioms} for every probe theorem of `nonce` that Lean reported on; None in place
    of the set when Lean also reported an error inside that theorem.

    A theorem whose tactic failed still gets an axiom report, with sorryAx in it. One that ran out of heartbeats gets
    an error and a report that names no axiom at all, so the report alone proves nothing: a probe counts only when no
    error lies within its own lines (`spans`, from probe_layout). One Lean never reached gets no report."""
    errors = sorted({int(m.group(1)) for m in re.finditer(r"^[^\s:]+:(\d+):\d+: error", log, re.M)})
    out = {}
    for m in re.finditer(r"'(OMA_TRIV_" + nonce + r"_(\d+|ok))' (does not depend on any axioms|depends on axioms: \[(.*?)\])",
                         log, re.S):
        key = m.group(2) if m.group(2) == "ok" else int(m.group(2))
        first, last = spans.get(m.group(1), (0, -1))
        if last < first or any(first <= e <= last for e in errors):
            out[key] = None
        else:
            out[key] = set() if m.group(4) is None else {a.strip() for a in m.group(4).replace("\n", " ").split(",") if a.strip()}
    return out


def verdict(results, defs):
    """What a probe says, from read_results: the tactics that closed the statement, and its tier (or None)."""
    closed, tried, unreached = [], 0, 0
    for i, tid, tier, tactic in tactics_for(defs):
        tried += 1
        if i not in results:
            unreached += 1
        elif results[i] is not None and results[i] <= ALLOWED_AXIOMS:
            closed.append({"id": tid, "tier": tier, "tactic": tactic})
    tier = min((c["tier"] for c in closed), key=TIERS.index) if closed else None
    return {"tier": tier, "closed": closed, "tried": tried, "unreached": unreached}


def run_lean(source, fc, timeout=TIMEOUT):
    """Compile `source` in the formal-conjectures checkout `fc`, as tools/check.sh does: (log, seconds, timed out)."""
    fd, path = tempfile.mkstemp(prefix="OMATriviality_", suffix=".lean", dir=fc)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(source)
        t0 = time.time()
        try:
            # Most probes fail, each with an error: Lean's default stops a file after 100 of them.
            p = subprocess.run(["lake", "env", "lean", "-DmaxErrors=1000000", os.path.basename(path)], cwd=fc,
                               capture_output=True, timeout=timeout)
            log, timed_out = p.stdout.decode("utf-8", "replace") + p.stderr.decode("utf-8", "replace"), False
        except subprocess.TimeoutExpired as e:
            log = (e.stdout or b"").decode("utf-8", "replace") + (e.stderr or b"").decode("utf-8", "replace")
            timed_out = True
        return log, round(time.time() - t0, 1), timed_out
    finally:
        try: os.unlink(path)
        except OSError: pass


def load(path):
    """(source, info) of a statement file, or (None, error text)."""
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            src = f.read()
        return src, statement_info(src, path)
    except (OSError, ValueError) as e:
        return None, str(e)


def probe(paths, fc, timeout=None, runner=run_lean):
    """Probe statement files in one Lean process; a list of results, one per path, in order. Never raises for a bad
    statement: the reason is in "error". A statement that cannot share a process is the caller's to send alone."""
    out, items = [None] * len(paths), []
    for k, path in enumerate(paths):
        base = {"id": os.path.basename(path)[:-5], "battery": BATTERY_VERSION}
        src, info = load(path)
        if src is None:
            out[k] = {**base, "error": info}
        else:
            items.append((k, base, src, info, secrets.token_hex(8)))
    if not items:
        return out
    if timeout is None:
        timeout = TIMEOUT + BATCH_TIMEOUT * (len(items) - 1)
    source, spans = probe_layout([(src, info, nonce) for _, _, src, info, nonce in items])
    log, seconds, timed_out = runner(source, fc, timeout)
    for k, base, _, info, nonce in items:
        results = read_results(log, nonce, spans)
        r = {**base, **verdict(results, info["defs"]), "decl": info["decl"],
             "seconds": round(seconds / len(items), 1), "batch": len(items)}
        if r["unreached"]:
            # Lean did not get through this statement's probes: the file ran out of time, or Lean itself stopped
            # (`decide` on `113317 ^ 202000 ^ 102007 % 622301` ends it with "INTERNAL PANIC: Nat.pow exponent is too big")
            r["timed_out" if timed_out else "crashed"] = True
        if "ok" not in results:
            pass   # never reached: nothing is known about this statement
        elif results["ok"] is None or not results["ok"] <= ALLOWED_AXIOMS:   # it uses main's type only: sorryAx means there is none
            r["error"] = "the statement did not compile: " + " ".join(log.split())[:300]
        out[k] = r
    return out


def certificate(path, tactic_id):
    """The proof file a certificate stands for: an ordinary submission, checked by tools/check.sh like any other."""
    src, info = load(path)
    if src is None:
        raise ValueError(info)
    for _, tid, _, _ in tactics_for(info["defs"]):
        if tid == tactic_id:
            tactic = next(t for i, _, t in BATTERY if i == tid)
            body = tactic.replace("{defs}", ", ".join(info["ns"] + "." + d for d in info["defs"]))
            return (f"import OMAStatements.{info['ns'][len('OMA.'):]}\n\n"
                    f"-- Triviality certificate (tools/triviality.py, battery {BATTERY_VERSION}, tactic {tactic_id}).\n\n"
                    f"theorem OMA.solution : type_of% @{info['decl']} := by\n  {body}\n")
    raise ValueError(f"no tactic {tactic_id} for this statement")


def load_results(path):
    rows = {}
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                try: r = json.loads(line)
                except ValueError: continue
                if isinstance(r, dict) and "id" in r:
                    rows[r["id"]] = r   # a later line replaces an earlier one
    return rows


def answered(r):
    """A line that settles its statement: every tactic was reached, the statement itself is the problem, or it was
    probed alone (what a process of its own could not finish, another run will not either)."""
    return bool(r.get("error")) or r.get("unreached", 1) == 0 or r.get("batch") == 1


def scan(directory, out_path, fc, ids=None, budget=None, shard=None, batch=1, runner=run_lean, log=sys.stderr):
    """Probe the statements of `directory` that `out_path` does not answer yet, appending one JSON line each.
    With batch > 1, statements that can share a Lean process are compiled together (one import of Mathlib for all of
    them). A shared process only ever says "no tactic closes it": a statement it closed or could not compile is probed
    again alone, and that answer is the one written, so no certificate rests on what another statement declared. When
    the file times out or a statement stops Lean, the first statement left unanswered is probed alone and the ones
    after it share a new process."""
    done = {k for k, r in load_results(out_path).items() if answered(r)}
    names = sorted(f[:-5] for f in os.listdir(directory) if f.endswith(".lean"))
    if ids is not None:   # these statements, in the order given (the most suspect first, say)
        have = set(names); names = [n for n in dict.fromkeys(ids) if n in have]
    if shard:
        names = [x for k, x in enumerate(names) if k % shard[1] == shard[0]]
    todo = [n for n in names if n not in done]
    start, count = time.time(), 0
    path = lambda n: os.path.join(directory, n + ".lean")
    with open(out_path, "a", encoding="utf-8") as f:
        def write(r):
            nonlocal count
            f.write(json.dumps(r, ensure_ascii=False) + "\n"); f.flush(); count += 1
            print(f"{r['id']}: {r.get('tier') or r.get('error') or '-'} ({r.get('seconds', 0)} s)", file=log, flush=True)
        pos = 0
        while pos < len(todo) and (budget is None or time.time() - start < budget):
            group = []
            while pos < len(todo) and len(group) < max(1, batch):
                name = todo[pos]; pos += 1
                src, info = load(path(name))
                if src is None or not info["batchable"]:
                    for r in probe([path(name)], fc, runner=runner): write(r)
                else:
                    group.append(name)
            while group:
                results, group = probe([path(n) for n in group], fc, runner=runner), []
                shared = len(results) > 1
                for k, r in enumerate(results):
                    if shared and not answered(r):
                        # Lean stopped or ran out of time in here: this one alone, the rest together again
                        write(probe([path(r["id"])], fc, runner=runner)[0])
                        group = [x["id"] for x in results[k + 1:]]
                        break
                    if shared and (r.get("tier") or r.get("error")):
                        r = probe([path(r["id"])], fc, runner=runner)[0]
                    write(r)
    return count, len(todo) - count


def review_labels(directory):
    """{id: "confirmed" | "flagged" | "known" | "checked"} from content/open_review.json and community_review.json
    (the first takes precedence, as the files say)."""
    labels = {}
    for name, keys in (("community_review.json", ("flagged", "known", "checked")),
                       ("open_review.json", ("confirmed", "flagged", "known"))):
        try:
            with open(os.path.join(directory, name), encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            continue
        for k in keys:
            for pid in data.get(k) or {}:
                labels[pid] = k
    return labels


def report(rows, labels=None):
    cols = TIERS + ["none"]
    by_tier = {t: 0 for t in cols}; errors = 0; table = {}
    for pid, r in rows.items():
        if r.get("error"):
            errors += 1; continue
        t = r.get("tier") or "none"; by_tier[t] += 1
        if labels is not None:
            table.setdefault(labels.get(pid, "unreviewed"), {x: 0 for x in cols})[t] += 1
    out = {"battery": BATTERY_VERSION, "statements": len(rows), "errors": errors, "by_tier": by_tier}
    if labels is not None:
        out["by_review"] = table
    return out


def positives(rows, labels=None):
    """The statements some tactic closed, strongest tier first: (id, tier, first closing tactic id, review verdict)."""
    out = [(pid, r["tier"], r["closed"][0]["id"], (labels or {}).get(pid, "unreviewed" if labels is not None else ""))
           for pid, r in rows.items() if r.get("tier") and r.get("closed") and not r.get("error")]
    return sorted(out, key=lambda x: (TIERS.index(x[1]), x[0]))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    fc_default = os.environ.get("OMA_FC", ".oma/formal-conjectures")
    sub.add_parser("battery")
    p = sub.add_parser("probe"); p.add_argument("files", nargs="+"); p.add_argument("--fc", default=fc_default)
    p.add_argument("--timeout", type=int)
    p = sub.add_parser("source"); p.add_argument("files", nargs="+")
    p = sub.add_parser("certificate"); p.add_argument("file"); p.add_argument("tactic_id")
    p = sub.add_parser("scan"); p.add_argument("dir"); p.add_argument("--out", required=True)
    p.add_argument("--fc", default=fc_default); p.add_argument("--ids"); p.add_argument("--budget", type=float)
    p.add_argument("--shard"); p.add_argument("--batch", type=int, default=1)
    p = sub.add_parser("report"); p.add_argument("results"); p.add_argument("--reviews")
    p.add_argument("--positives", action="store_true")
    a = ap.parse_args(argv)
    if a.cmd == "battery":
        print(json.dumps({"version": BATTERY_VERSION, "heartbeats": HEARTBEATS, "tiers": TIERS,
                          "tactics": [{"id": i, "tier": t, "tactic": x} for i, t, x in BATTERY]}, indent=2))
    elif a.cmd == "source":
        items = []
        for path in a.files:
            src, info = load(path)
            if src is None:
                print(f"triviality: {path}: {info}", file=sys.stderr); return 2
            items.append((src, info, format(len(items), "016x")))
        sys.stdout.write(probe_source(items))
    elif a.cmd == "probe":
        results = probe(a.files, a.fc, a.timeout)
        for r in results:
            print(json.dumps(r, ensure_ascii=False))
        return 2 if any(r.get("error") for r in results) else 0
    elif a.cmd == "certificate":
        try: sys.stdout.write(certificate(a.file, a.tactic_id))
        except ValueError as e:
            print(f"triviality: {e}", file=sys.stderr); return 2
    elif a.cmd == "scan":
        ids = None
        if a.ids:
            with open(a.ids, encoding="utf-8") as f:
                ids = [l.strip() for l in f if l.strip()]
        shard = None
        if a.shard:
            m = re.fullmatch(r"(\d+)/(\d+)", a.shard)
            if not m or int(m.group(1)) >= int(m.group(2)):
                print("triviality: --shard is I/N with I < N", file=sys.stderr); return 2
            shard = (int(m.group(1)), int(m.group(2)))
        n, left = scan(a.dir, a.out, a.fc, ids, a.budget, shard, a.batch)
        print(f"probed {n}, {left} left", file=sys.stderr)
    elif a.cmd == "report":
        rows, labels = load_results(a.results), review_labels(a.reviews) if a.reviews else None
        if a.positives:
            for row in positives(rows, labels):
                print("\t".join(row))
        else:
            print(json.dumps(report(rows, labels), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
