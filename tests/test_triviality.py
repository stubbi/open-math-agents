#!/usr/bin/env python3
"""tools/triviality.py: which one-line tactics close a statement, and the certificates that follow.

Run: python3 -I tests/test_triviality.py
Everything here runs without Lean, against a compiler stand-in that answers as Lean does (its three kinds of report
were copied from real runs). With OMA_FC pointing at a formal-conjectures checkout that has the Mathlib cache, and
`lake` on the PATH, the last class also compiles a set of calibration statements for real and checks each one's tier.
"""
import json, os, re, shutil, subprocess, sys, tempfile, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import triviality as T  # noqa: E402

TABLE = """def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 6
  | 3 => 11
  | _ => 0
"""


def statement(pid, body, head="import Mathlib\n\n/-! A statement. -/\n", close=True):
    ns = "OMA.S_" + re.sub(r"[^A-Za-z0-9]", "_", pid)
    return f"{head}\nnamespace {ns}\n\n{body}\n" + (f"\nend {ns}\n" if close else "")


CASES = {  # id: (body, the tier a real Lean run gives it)
    "cal-refl": (TABLE + "\ndef mainStatement : Prop :=\n  ∀ n : ℕ, a n = a n\n\ntheorem main : mainStatement := by\n  sorry", "vacuous"),
    "cal-true": (TABLE + "\ntheorem main : True := by\n  sorry", "vacuous"),
    "cal-hyp": (TABLE + "\ntheorem main : ∀ n : ℕ, a n > 5 → a n > 5 := by\n  sorry", "vacuous"),
    "cal-taut": (TABLE + "\ntheorem main : ∀ n : ℕ, (a n = 1 ∧ a n = 6) → a n = 6 := by\n  sorry", "vacuous"),
    "cal-eval": (TABLE + "\ntheorem main : a 3 = 11 := by\n  sorry", "definitional"),
    "cal-ifdef": ("def a (n : ℕ) : ℤ :=\n  if n = 2 then -1 else 72 * n - 155\n\n"
                  "theorem main : ∀ n : ℕ, n > 2 → a n = 72 * n - 155 := by\n  sorry", "definitional"),
    "cal-table": (TABLE + "\ntheorem main : ∀ n : ℕ, n < 4 → a n ≤ 11 := by\n  sorry", "definitional"),
    "cal-arith": ("theorem main : ∀ n : ℕ, n + n = 2 * n := by\n  sorry", "decidable"),
    "cal-unrelated": (TABLE + "\ntheorem main : ∃ D : ℝ, ∀ᶠ N : ℕ in Filter.atTop, "
                     "(Finset.range N).card = Nat.floor ((N : ℝ) ^ D) := by\n  sorry", None),
    "cal-hard": ("def IsGoldbach (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n\n\n"
                 "theorem main : ∀ n : ℕ, 2 < n → Even n → IsGoldbach n := by\n  sorry", None),
    "cal-false": (TABLE + "\ntheorem main : ∀ n : ℕ, a n = 1 := by\n  sorry", None),
}


def write(directory, pid, body, **kw):
    path = Path(directory, pid + ".lean")
    path.write_text(statement(pid, body, **kw), encoding="utf-8")
    return str(path)


class FakeLean:
    """Answers a probe file the way Lean does. `closes` maps a statement id to the battery ids that prove it;
    `timeouts` to those that run out of heartbeats; `broken` lists statements whose `main` does not compile; with
    `stop_after` the file "times out" once that many statements were reported; `crash` = (statement, battery id)
    ends the process there, as a panic does; `only_in_batch` maps a statement to tactics that close it only when it
    shares the file with others (what a neighbour's instance or simp lemma could do)."""

    def __init__(self, closes=None, timeouts=None, broken=(), stop_after=None, crash=None, only_in_batch=None):
        self.closes, self.timeouts, self.broken = closes or {}, timeouts or {}, set(broken)
        self.stop_after, self.crash, self.only_in_batch, self.calls = stop_after, crash, only_in_batch or {}, []

    def __call__(self, source, fc, timeout):
        self.calls.append(source)
        ids = [i for i, _, _ in T.BATTERY]
        log, pid, seen = [], None, 0
        lines = source.split("\n")
        shared = source.count("-- triviality probe") > 1
        for n, line in enumerate(lines, 1):
            m = re.match(r"namespace OMA\.S_(\w+)$", line)
            if m and n > 1 and lines[n - 2].startswith("-- triviality probe"):
                pid = m.group(1).replace("_", "-"); seen += 1
                if self.stop_after is not None and seen > self.stop_after:
                    return "\n".join(log) + "\n", 1.0, True
            m = re.match(r"#print axioms _root_\.(OMA_TRIV_[0-9a-f]+_(\d+|ok))$", line)
            if not m:
                continue
            name, key = m.group(1), m.group(2)
            if key == "ok":
                log.append(f"'{name}' depends on axioms: [sorryAx]" if pid in self.broken
                           else f"'{name}' does not depend on any axioms")
                continue
            tid = ids[int(key)]
            if self.crash == (pid, tid):
                return "\n".join(log) + "\nINTERNAL PANIC: Nat.pow exponent is too big\n", 1.0, False
            if shared and tid in self.only_in_batch.get(pid, ()):
                log.append(f"'{name}' does not depend on any axioms")
            elif pid in self.broken:
                log += [f"Probe.lean:{n - 2}:2: error: unknown identifier", f"'{name}' depends on axioms: [sorryAx]"]
            elif tid in self.timeouts.get(pid, ()):
                # what Lean 4.33 prints after a heartbeat timeout: an error, then a report that names no axiom
                log += [f"Probe.lean:{n - 4}:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats "
                        f"({T.HEARTBEATS}) has been reached", f"'{name}' does not depend on any axioms"]
            elif tid in self.closes.get(pid, ()):
                log.append(f"'{name}' depends on axioms: [propext,\n Classical.choice, Quot.sound]")
            else:
                log += [f"Probe.lean:{n - 1}:2: error: unsolved goals\n⊢ False", f"'{name}' depends on axioms: [sorryAx]"]
        return "\n".join(log) + "\n", 1.0, False


class StatementTest(unittest.TestCase):
    def test_namespace_declaration_and_definitions(self):
        info = T.statement_info(statement("oeis-a000001", CASES["cal-refl"][0]))
        self.assertEqual((info["ns"], info["decl"]), ("OMA.S_oeis_a000001", "OMA.S_oeis_a000001.main"))
        self.assertEqual(info["defs"], ["a", "mainStatement"])
        self.assertTrue(info["batchable"])

    def test_definitions_in_comments_and_strings_do_not_count(self):
        body = '/- def ghost : ℕ := 0 -/\n-- def other : ℕ := 1\ndef s : String := "def inner : ℕ := 2"\n\ntheorem main : s = s := by\n  sorry'
        self.assertEqual(T.statement_info(statement("x", body))["defs"], ["s"])

    def test_modifiers_and_attributes(self):
        body = "@[simp] noncomputable def f (x : ℝ) : ℝ := x\nprivate abbrev g := f\n\ntheorem main : g 0 = f 0 := by\n  sorry"
        self.assertEqual(T.statement_info(statement("x", body))["defs"], ["f", "g"])

    def test_refuses_what_is_not_a_statement(self):
        for src, why in (("import Mathlib\ntheorem main : True := by sorry\n", "namespace"),
                         (statement("x", "def a := 1"), "theorem main"),
                         ("namespace OMA.R_x\ntheorem main : True := by sorry\nend OMA.R_x\n", "namespace")):
            with self.assertRaises(ValueError) as e:
                T.statement_info(src)
            self.assertIn(why, str(e.exception))

    def test_namespace_must_match_the_file_name(self):
        src = statement("oeis-a000001", CASES["cal-true"][0])
        self.assertEqual(T.statement_info(src, "statements/oeis-a000001.lean")["ns"], "OMA.S_oeis_a000001")
        with self.assertRaises(ValueError):
            T.statement_info(src, "statements/oeis-a000002.lean")

    def test_what_may_share_a_lean_process(self):
        ok = CASES["cal-refl"][0]
        self.assertFalse(T.statement_info(statement("x", ok, close=False))["batchable"])          # namespace left open
        self.assertFalse(T.statement_info("import Mathlib\ndef leak := 1\n" + statement("x", ok, head=""))["batchable"])
        self.assertFalse(T.statement_info(statement("x", ok) + "\ntheorem late : True := trivial\n")["batchable"])
        self.assertFalse(T.statement_info("universe u\n" + statement("x", ok, head="import Mathlib\n"))["batchable"])
        self.assertTrue(T.statement_info("import Mathlib\nopen Nat\nset_option autoImplicit false\n" + statement("x", ok, head=""))["batchable"])
        # an instance or a simp attribute inside the namespace still shares: scan probes again, alone, whatever a
        # shared process closed (test_what_a_shared_process_closed_is_probed_again_alone)
        inside = TABLE + "instance : Inhabited ℕ := ⟨0⟩\n@[simp] theorem helper : a 0 = 1 := rfl\n\ntheorem main : a 0 = 1 := by\n  sorry"
        self.assertTrue(T.statement_info(statement("x", inside))["batchable"])


class BatteryTest(unittest.TestCase):
    def test_shape(self):
        ids = [i for i, _, _ in T.BATTERY]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertTrue(all(t in T.TIERS for _, t, _ in T.BATTERY))
        tiers = [T.TIERS.index(t) for _, t, _ in T.BATTERY]
        self.assertEqual(tiers, sorted(tiers), "a statement's tier is the first tactic that closes it")

    def test_the_vacuous_tier_unfolds_nothing_and_does_not_compute(self):
        for tid, tier, tactic in T.BATTERY:
            if tier == "vacuous":
                self.assertNotIn("{defs}", tactic, tid)
                self.assertNotRegex(tactic, r"\b(simp|decide|omega|norm_num|aesop|grind|tauto)\b", tid)
                self.assertNotRegex(tactic, r"(?<!with_reducible )\brfl\b", tid)

    def test_nothing_in_it_skips_the_kernel_or_adds_axioms(self):
        for tid, _, tactic in T.BATTERY:
            self.assertNotRegex(tactic, r"native_decide|sorry|admit|ofReduceBool|implemented_by|unsafe", tid)

    def test_repeat_intro_is_parenthesized(self):
        # `repeat intro; t` is `repeat (intro; t)`: it stops at the first binder where `t` fails
        for tid, _, tactic in T.BATTERY:
            self.assertNotRegex(tactic, r"(?<!\()repeat intro", tid)

    def test_tactics_that_need_definitions_are_skipped_without_any(self):
        self.assertTrue(all("{defs}" not in t for _, _, _, t in T.tactics_for([])))
        self.assertLess(len(T.tactics_for([])), len(T.tactics_for(["a"])))
        self.assertIn("simp only [a, b]", [t for _, i, _, t in T.tactics_for(["a", "b"]) if i == "unfold"][0])


class SourceTest(unittest.TestCase):
    def setUp(self):
        self.items = []
        for k, pid in enumerate(("cal-refl", "cal-arith")):
            src = statement(pid, CASES[pid][0])
            self.items.append((src, T.statement_info(src), format(k, "016x")))

    def test_one_statement(self):
        src, info, nonce = self.items[0]
        out = T.probe_source([self.items[0]])
        self.assertTrue(out.startswith("import Mathlib\n"))
        self.assertEqual(out.count("import Mathlib"), 1)
        self.assertIn("theorem main : mainStatement := by\n  sorry", out)
        self.assertNotIn("section OMA_TRIV", out)
        probes = out[out.index("-- triviality probe"):]
        self.assertTrue(probes.split("\n")[1] == "namespace OMA.S_cal_refl" and probes.rstrip().endswith("end OMA.S_cal_refl"))
        self.assertEqual(probes.count("theorem _root_.OMA_TRIV_"), len(T.BATTERY) + 1)
        self.assertEqual(probes.count(f"set_option maxHeartbeats {T.HEARTBEATS} in"), len(T.BATTERY))
        self.assertIn("type_of% @_root_.OMA.S_cal_refl.main", probes)

    def test_several_statements_share_the_imports_and_stay_apart(self):
        out = T.probe_source(self.items)
        self.assertEqual(out.count("import Mathlib"), 1)
        for _, info, nonce in self.items:
            self.assertEqual(out.count(f"section OMA_TRIV_{nonce}\n"), 1)
            self.assertEqual(out.count(f"end OMA_TRIV_{nonce}\n"), 1)
        self.assertLess(out.index("end OMA_TRIV_" + self.items[0][2]), out.index("section OMA_TRIV_" + self.items[1][2]))

    def test_spans_cover_each_probe_from_its_options_to_its_report(self):
        out, spans = T.probe_layout([self.items[0]])
        lines = out.split("\n")
        self.assertEqual(len(spans), len(T.BATTERY) + 1)
        for name, (first, last) in spans.items():
            self.assertEqual(lines[last - 1], f"#print axioms _root_.{name}")
            self.assertTrue(lines[first - 1].startswith(("set_option maxHeartbeats", "theorem _root_." + name)))
        ordered = sorted(spans.values())
        self.assertTrue(all(a[1] < b[0] for a, b in zip(ordered, ordered[1:])), "spans do not overlap")

    def test_a_statement_that_sets_options_or_quotes_the_marker_does_not_move_the_spans(self):
        body = ("set_option maxHeartbeats 40000 in\n-- triviality probe (tools/triviality.py): generated\n"
                "def a : ℕ := 1\n\ntheorem main : a = a := by\n  sorry")
        src = statement("cal-opts", body)
        out, spans = T.probe_layout([(src, T.statement_info(src), "cd" * 8)])
        lines = out.split("\n")
        first, last = spans["OMA_TRIV_" + "cd" * 8 + "_ok"]
        self.assertTrue(lines[first - 1].startswith("theorem _root_.OMA_TRIV_") and last == first + 1)
        self.assertGreater(first, lines.index("  sorry") + 1)


class ReadTest(unittest.TestCase):
    def setUp(self):
        src = statement("cal-refl", CASES["cal-refl"][0])
        self.info, self.nonce = T.statement_info(src), "ab" * 8
        self.source, self.spans = T.probe_layout([(src, self.info, self.nonce)])

    def name(self, k):
        return f"OMA_TRIV_{self.nonce}_{k}"

    def test_proved_failed_and_extra_axioms(self):
        log = (f"'{self.name(0)}' does not depend on any axioms\n"
               f"'{self.name(1)}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
               f"F.lean:{self.spans[self.name(2)][0] + 3}:2: error: unsolved goals\n'{self.name(2)}' depends on axioms: [sorryAx]\n"
               f"'{self.name(3)}' depends on axioms: [propext, Lean.ofReduceBool]\n")
        r = T.read_results(log, self.nonce, self.spans)
        self.assertEqual(r[0], set()); self.assertEqual(r[1], {"propext", "Classical.choice", "Quot.sound"})
        self.assertIsNone(r[2])
        v = T.verdict(r, self.info["defs"])
        self.assertEqual([c["id"] for c in v["closed"]], [T.BATTERY[0][0], T.BATTERY[1][0]])
        self.assertEqual(v["unreached"], v["tried"] - 4)

    def test_a_heartbeat_timeout_is_not_a_proof(self):
        # Seen with Lean 4.33.1 on oeis-a218263 (a holonomic recurrence, confirmed by two reviewers): `aesop` ran out
        # of heartbeats, Lean printed the error, and `#print axioms` then said the theorem depends on no axiom.
        first, _ = self.spans[self.name(5)]
        log = (f"F.lean:{first}:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (40000) has been reached\n"
               f"'{self.name(5)}' does not depend on any axioms\n")
        r = T.read_results(log, self.nonce, self.spans)
        self.assertIsNone(r[5])
        self.assertIsNone(T.verdict(r, self.info["defs"])["tier"])

    def test_an_error_elsewhere_does_not_cancel_a_proof(self):
        first, last = self.spans[self.name(4)]
        log = f"F.lean:{last + 1}:0: error: later\nF.lean:{first - 1}:0: error: earlier\n'{self.name(4)}' does not depend on any axioms\n"
        self.assertEqual(T.read_results(log, self.nonce, self.spans)[4], set())

    def test_a_statement_cannot_forge_a_result(self):
        # the statement can print anything, but it cannot know the names of the probes that follow it
        log = ("'OMA_TRIV_0000000000000000_0' does not depend on any axioms\n'OMA.S_cal_refl.main' does not depend on any axioms\n"
               f"'{self.name(9)}x' does not depend on any axioms\n")
        self.assertEqual(T.read_results(log, self.nonce, self.spans), {})

    def test_tier_is_the_first_that_closes(self):
        ids = [i for i, _, _ in T.BATTERY]
        results = {k: {"sorryAx"} for k in range(len(ids))}
        results[ids.index("simp")] = set(); results[ids.index("unfold_decide")] = set()
        self.assertEqual(T.verdict(results, ["a"])["tier"], "definitional")
        results[ids.index("refl")] = {"Classical.choice"}
        self.assertEqual(T.verdict(results, ["a"])["tier"], "vacuous")


class ProbeTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp(); self.addCleanup(shutil.rmtree, self.dir)
        self.paths = {pid: write(self.dir, pid, body) for pid, (body, _) in CASES.items()}

    def test_results_in_order_with_their_tiers(self):
        fake = FakeLean(closes={"cal-refl": ["refl", "unfold", "simp"], "cal-eval": ["unfold_decide", "rfl"], "cal-arith": ["omega"]})
        out = T.probe([self.paths[p] for p in ("cal-arith", "cal-refl", "cal-eval", "cal-unrelated")], "fc", runner=fake)
        self.assertEqual([r["id"] for r in out], ["cal-arith", "cal-refl", "cal-eval", "cal-unrelated"])
        self.assertEqual([r["tier"] for r in out], ["decidable", "vacuous", "definitional", None])
        self.assertEqual(len(fake.calls), 1, "one Lean process for all of them")
        self.assertTrue(all(r["unreached"] == 0 and r["batch"] == 4 and "error" not in r for r in out))
        self.assertEqual(out[1]["closed"][1]["tactic"], "(repeat intro); simp only [a, mainStatement]")

    def test_timeout_inside_a_probe_closes_nothing(self):
        fake = FakeLean(closes={"cal-hard": ["omega"]}, timeouts={"cal-hard": ["aesop", "simp"]})
        r = T.probe([self.paths["cal-hard"]], "fc", runner=fake)[0]
        self.assertEqual([c["id"] for c in r["closed"]], ["omega"])

    def test_a_statement_that_does_not_compile(self):
        r = T.probe([self.paths["cal-false"], self.paths["cal-refl"]], "fc", runner=FakeLean(broken=["cal-false"], closes={"cal-refl": ["refl"]}))
        self.assertIn("did not compile", r[0]["error"]); self.assertIsNone(r[0]["tier"])
        self.assertEqual(r[1]["tier"], "vacuous"); self.assertNotIn("error", r[1])

    def test_a_file_that_is_not_a_statement(self):
        bad = Path(self.dir, "notes.lean"); bad.write_text("theorem main : True := trivial\n")
        fake = FakeLean()
        out = T.probe([str(bad), self.paths["cal-true"], str(Path(self.dir, "absent.lean"))], "fc", runner=fake)
        self.assertIn("namespace", out[0]["error"]); self.assertIn("No such file", out[2]["error"])
        self.assertEqual(out[1]["id"], "cal-true"); self.assertEqual(len(fake.calls), 1)

    def test_file_timeout_leaves_the_rest_unreached(self):
        out = T.probe([self.paths[p] for p in ("cal-refl", "cal-arith", "cal-hard")], "fc",
                      runner=FakeLean(closes={"cal-refl": ["refl"]}, stop_after=1))
        self.assertEqual((out[0]["tier"], out[0]["unreached"]), ("vacuous", 0))
        self.assertTrue(T.answered(out[0]) and "timed_out" not in out[0], "what Lean did report stands")
        self.assertTrue(all(r["timed_out"] and r["unreached"] == r["tried"] and not T.answered(r) and "error" not in r
                            for r in out[1:]))
        alone = T.probe([self.paths["cal-hard"]], "fc", runner=FakeLean(stop_after=0))[0]
        self.assertTrue(alone["timed_out"] and T.answered(alone), "alone, a timeout is the answer")


class ScanTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp(); self.addCleanup(shutil.rmtree, self.dir)
        self.st = Path(self.dir, "statements"); self.st.mkdir()
        for pid, (body, _) in CASES.items():
            write(self.st, pid, body)
        self.out = str(Path(self.dir, "out.jsonl"))
        self.closes = {"cal-refl": ["refl"], "cal-arith": ["omega"], "cal-table": ["unfold_decide"]}
        self.quiet = open(os.devnull, "w"); self.addCleanup(self.quiet.close)

    def scan(self, fake, **kw):
        return T.scan(str(self.st), self.out, "fc", runner=fake, log=self.quiet, **kw)

    def test_batches_and_resumes(self):
        fake = FakeLean(closes=self.closes)
        self.assertEqual(self.scan(fake, batch=4), (11, 0))
        self.assertEqual([c.count("-- triviality probe") for c in fake.calls], [4, 1, 4, 1, 1, 3])   # each positive again, alone
        rows = T.load_results(self.out)
        self.assertEqual({k: r["tier"] for k, r in rows.items() if r["tier"]},
                         {"cal-refl": "vacuous", "cal-arith": "decidable", "cal-table": "definitional"})
        again = FakeLean(closes=self.closes)
        self.assertEqual(self.scan(again, batch=4), (0, 0)); self.assertEqual(again.calls, [])

    def test_ids_shard_and_budget(self):
        self.assertEqual(self.scan(FakeLean(), ids=["cal-true", "cal-hard", "absent", "cal-true"]), (2, 0))
        with open(self.out) as f:
            self.assertEqual([json.loads(l)["id"] for l in f], ["cal-true", "cal-hard"], "in the order given")
        os.remove(self.out)
        self.assertEqual(self.scan(FakeLean(), shard=(0, 2))[0] + self.scan(FakeLean(), shard=(1, 2))[0], 11)
        os.remove(self.out)
        self.assertEqual(self.scan(FakeLean(), budget=-1), (0, 11))

    def test_a_statement_a_timed_out_batch_did_not_reach_is_probed_alone(self):
        fake = FakeLean(closes=self.closes, stop_after=1)
        self.scan(fake, ids=["cal-arith", "cal-refl", "cal-table"], batch=3)
        # the file times out after one statement, every time: the first (closed) again alone, the second alone
        # because the file stopped there, then the third in a "shared" process of one
        self.assertEqual([c.count("-- triviality probe") for c in fake.calls], [3, 1, 1, 1])
        rows = T.load_results(self.out)
        self.assertEqual({k: r["tier"] for k, r in rows.items()}, {"cal-arith": "decidable", "cal-refl": "vacuous", "cal-table": "definitional"})
        self.assertTrue(all(T.answered(r) for r in rows.values()))

    def test_what_a_shared_process_closed_is_probed_again_alone(self):
        # in a shared file cal-hard "falls" to simp; alone it does not, and alone is what counts
        fake = FakeLean(closes=self.closes, only_in_batch={"cal-hard": ["simp"]})
        self.scan(fake, ids=["cal-hard", "cal-refl", "cal-false", "cal-unrelated"], batch=4)
        self.assertEqual([c.count("-- triviality probe") for c in fake.calls], [4, 1, 1])   # the batch, then both positives
        rows = T.load_results(self.out)
        self.assertEqual((rows["cal-hard"]["tier"], rows["cal-hard"]["batch"]), (None, 1))
        self.assertEqual((rows["cal-refl"]["tier"], rows["cal-refl"]["batch"]), ("vacuous", 1))
        self.assertEqual(rows["cal-false"]["batch"], 4)

    def test_a_statement_that_stops_lean(self):
        fake = FakeLean(closes=self.closes, crash=("cal-eval", "decide"))
        self.scan(fake, ids=["cal-arith", "cal-eval", "cal-table", "cal-hard"], batch=4)
        rows = T.load_results(self.out)
        # cal-arith was answered before the crash (a positive, so probed again alone); cal-eval, where Lean stopped,
        # alone; the two after it share a new process, and its positive is probed again alone
        self.assertEqual([c.count("-- triviality probe") for c in fake.calls], [4, 1, 1, 2, 1])
        self.assertTrue(rows["cal-eval"]["crashed"] and rows["cal-eval"]["unreached"] > 0 and "error" not in rows["cal-eval"])
        self.assertEqual({k: r["tier"] for k, r in rows.items()}, {"cal-arith": "decidable", "cal-eval": None, "cal-table": "definitional", "cal-hard": None})
        self.assertTrue(all(T.answered(r) for r in rows.values()))
        again = FakeLean(closes=self.closes, crash=("cal-eval", "decide"))
        self.assertEqual(self.scan(again, ids=["cal-arith", "cal-eval", "cal-table", "cal-hard"], batch=4), (0, 0))

    def test_a_statement_that_cannot_share_a_process_goes_alone(self):
        write(self.st, "cal-open", CASES["cal-refl"][0], close=False)
        fake = FakeLean(closes={"cal-open": ["refl"]})
        self.scan(fake, ids=["cal-open", "cal-true", "cal-hard"], batch=3)
        self.assertEqual(sorted(c.count("-- triviality probe") for c in fake.calls), [1, 2])
        self.assertEqual(T.load_results(self.out)["cal-open"]["tier"], "vacuous")

    def test_unanswered_lines_are_probed_again(self):
        with open(self.out, "w") as f:
            f.write(json.dumps({"id": "cal-refl", "tier": None, "unreached": 3, "tried": 19, "timed_out": True}) + "\n")
            f.write(json.dumps({"id": "cal-true", "tier": "vacuous", "unreached": 0, "tried": 4}) + "\n")
            f.write("not json\n")
        fake = FakeLean(closes=self.closes)
        self.assertEqual(self.scan(fake, ids=["cal-refl", "cal-true"]), (1, 0))
        self.assertEqual(T.load_results(self.out)["cal-refl"]["tier"], "vacuous")   # the later line replaces the earlier


class CertificateTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp(); self.addCleanup(shutil.rmtree, self.dir)

    def test_text(self):
        path = write(self.dir, "oeis-a000001", CASES["cal-refl"][0])
        cert = T.certificate(path, "unfold")
        self.assertTrue(cert.startswith("import OMAStatements.S_oeis_a000001\n"))
        self.assertIn("theorem OMA.solution : type_of% @OMA.S_oeis_a000001.main := by\n"
                      "  (repeat intro); simp only [OMA.S_oeis_a000001.a, OMA.S_oeis_a000001.mainStatement]\n", cert)
        self.assertIn("with_reducible rfl", T.certificate(path, "refl"))

    def test_unknown_or_inapplicable_tactic(self):
        with self.assertRaises(ValueError):
            T.certificate(write(self.dir, "x", CASES["cal-refl"][0]), "no_such")
        with self.assertRaises(ValueError):
            T.certificate(write(self.dir, "y", CASES["cal-arith"][0]), "unfold")   # nothing to unfold

    def test_every_certificate_is_an_ordinary_submission_for_the_gate(self):
        """tools/lint.py accepts each one as proofs/<id>.lean, in a copy of the repository layout (as tests/test_lint.py)."""
        with open(ROOT / "data" / "extra.json", encoding="utf-8") as f:
            pid = json.load(f)["problems"][0]["id"]   # a problem that waits for a statement
        tmp = Path(self.dir, "repo")
        for d in ("data", "proofs", "statements", "reductions", "tools"):
            (tmp / d).mkdir(parents=True)
        for f in ("catalog.json", "extra.json", "placeholders.json"):
            shutil.copy(ROOT / "data" / f, tmp / "data")
        for f in ("lint.py", "large_proofs.txt"):
            if (ROOT / "tools" / f).exists():
                shutil.copy(ROOT / "tools" / f, tmp / "tools")
        st = write(tmp / "statements", pid, CASES["cal-refl"][0])
        for tid, _, _ in T.BATTERY:
            (tmp / "proofs" / f"{pid}.lean").write_text(T.certificate(st, tid), encoding="utf-8")
            r = subprocess.run([sys.executable, "-I", "tools/lint.py", f"proofs/{pid}.lean", "data/catalog.json"],
                               cwd=tmp, capture_output=True, text=True)
            out = json.loads(r.stdout)
            self.assertTrue(out.get("ok") is True and r.returncode == 0, f"{tid}: {out.get('errors')}")
            self.assertEqual(out.get("target"), f"type_of% @OMA.S_{re.sub(r'[^A-Za-z0-9]', '_', pid)}.main", tid)


class ReportTest(unittest.TestCase):
    def test_counts_and_review_verdicts(self):
        d = tempfile.mkdtemp(); self.addCleanup(shutil.rmtree, d)
        Path(d, "open_review.json").write_text(json.dumps({"about": "x", "confirmed": {"p1": {}, "p5": {}}, "flagged": {"p2": {}}, "known": {}, "reviewed": "d"}))
        Path(d, "community_review.json").write_text(json.dumps({"flagged": {"p3": {}, "p1": {}}, "known": {"p4": {}}, "checked": {}}))
        labels = T.review_labels(d)
        self.assertEqual(labels, {"p1": "confirmed", "p2": "flagged", "p3": "flagged", "p4": "known", "p5": "confirmed"})
        rows = {"p1": {"id": "p1", "tier": None}, "p2": {"id": "p2", "tier": "vacuous"},
                "p3": {"id": "p3", "tier": "decidable"}, "p4": {"id": "p4", "tier": None, "error": "the statement did not compile"},
                "p6": {"id": "p6", "tier": "definitional"}}
        r = T.report(rows, labels)
        self.assertEqual(r["by_tier"], {"vacuous": 1, "definitional": 1, "decidable": 1, "none": 1})
        self.assertEqual((r["statements"], r["errors"]), (5, 1))
        self.assertEqual(r["by_review"]["flagged"], {"vacuous": 1, "definitional": 0, "decidable": 1, "none": 0})
        self.assertEqual(r["by_review"]["unreviewed"]["definitional"], 1)
        self.assertNotIn("by_review", T.report(rows))
        for r in rows.values():
            if r.get("tier"):
                r["closed"] = [{"id": "refl", "tier": r["tier"], "tactic": "t"}]
        self.assertEqual(T.positives(rows, labels), [("p2", "vacuous", "refl", "flagged"), ("p6", "definitional", "refl", "unreviewed"),
                                                     ("p3", "decidable", "refl", "flagged")])
        self.assertEqual([x[3] for x in T.positives(rows)], ["", "", ""])


class CliTest(unittest.TestCase):
    def run_cli(self, *args):
        return subprocess.run([sys.executable, "-I", str(ROOT / "tools" / "triviality.py"), *args], capture_output=True, text=True)

    def test_battery_source_certificate(self):
        d = tempfile.mkdtemp(); self.addCleanup(shutil.rmtree, d)
        path = write(d, "cal-refl", CASES["cal-refl"][0])
        b = json.loads(self.run_cli("battery").stdout)
        self.assertEqual((b["version"], len(b["tactics"])), (T.BATTERY_VERSION, len(T.BATTERY)))
        src = self.run_cli("source", path)
        self.assertEqual(src.returncode, 0); self.assertIn("OMA_TRIV_0000000000000000_ok", src.stdout)
        self.assertEqual(self.run_cli("certificate", path, "refl").returncode, 0)
        bad = self.run_cli("certificate", path, "nope")
        self.assertEqual(bad.returncode, 2); self.assertIn("triviality:", bad.stderr)
        self.assertEqual(self.run_cli("scan", d, "--out", str(Path(d, "o.jsonl")), "--shard", "3/2").returncode, 2)


@unittest.skipUnless(os.environ.get("OMA_FC") and shutil.which("lake"), "needs OMA_FC (formal-conjectures with the Mathlib cache) and lake")
class RealLeanTest(unittest.TestCase):
    """The calibration statements, compiled for real: each lands in the tier written next to it above."""

    def test_calibration(self):
        d = tempfile.mkdtemp(); self.addCleanup(shutil.rmtree, d)
        paths = [write(d, pid, body) for pid, (body, _) in CASES.items()]
        broken = write(d, "cal-broken", "theorem main : ∀ n : ℕ, undefinedThing n = 1 := by\n  sorry")
        out = {r["id"]: r for r in T.probe(paths + [broken], os.environ["OMA_FC"])}
        for pid, (_, tier) in CASES.items():
            self.assertEqual((out[pid]["tier"], out[pid]["unreached"], out[pid].get("error")), (tier, 0, None), pid)
        self.assertIn("did not compile", out["cal-broken"]["error"])
        alone = T.probe([paths[0]], os.environ["OMA_FC"])[0]            # the same statement in a process of its own
        self.assertEqual([c["id"] for c in alone["closed"]], [c["id"] for c in out[alone["id"]]["closed"]])


if __name__ == "__main__":
    unittest.main()
