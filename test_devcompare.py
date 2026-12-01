"""Tests for devcompare: python3 -m unittest"""

import random
import tempfile
import threading
import time
import unittest
from argparse import Namespace
from pathlib import Path
from unittest import mock

import devcompare
from devcompare import (BenchRun, classify_dump, compare_timings,
                        parse_bench, parity, path_changes, run_problems,
                        timing_outcome, timing_samples, to_confirm, verdicts)

KEY = "src/marker/marker"
DATA = Path(__file__).resolve().parent / "testdata"
# marker's dump lines on develop (A) and on #2236 (B), from a real run
A = (DATA / "marker-A.dump").read_text().splitlines()
B = (DATA / "marker-B.dump").read_text().splitlines()
SPLIT_CONST = "CONST marker Split min$fun(min$bool,min$bool)"


def differs(la, lb, key=KEY):
    return classify_dump(key, la, lb) == "differing"


class AllowedAdditions(unittest.TestCase):
    def test_real_split_and_excludex_additions_are_allowed(self):
        self.assertEqual(len(B) - len(A), 6)
        self.assertEqual(classify_dump(KEY, A, B), "allowed")

    def test_identical_dumps_are_same(self):
        self.assertEqual(classify_dump(KEY, A, list(A)), "same")

    def test_duplicated_allowed_line_differs(self):
        self.assertTrue(differs(A, B + [SPLIT_CONST]))

    def test_another_addition_differs(self):
        self.assertTrue(differs(A, B + ["CONST marker Other min$bool"]))

    def test_allowed_lines_in_another_theory_differ(self):
        self.assertTrue(differs(A, B, key="src/bool/bool"))

    def test_changed_allowed_line_differs(self):
        lb = [l.replace("Split min$fun(min$bool,min$bool)",
                        "Split min$fun('a,min$bool)") for l in B]
        self.assertTrue(differs(A, lb))

    def test_changed_existing_entry_differs(self):
        lb = [l.replace("C(bool$T:min$bool)", "C(bool$F:min$bool)")
              if l.startswith("THM marker definition Exclude_def") else l
              for l in B]
        self.assertTrue(differs(A, lb))

    def test_removed_existing_entry_differs(self):
        lb = [l for l in B if not l.startswith("CONST marker hide ")]
        self.assertTrue(differs(A, lb))

    def test_reordered_set_records_differ(self):
        sets = [i for i, l in enumerate(B) if l.startswith("SET ")]
        lb = list(B)
        lb[sets[0]], lb[sets[1]] = lb[sets[1]], lb[sets[0]]
        self.assertTrue(differs(A, lb))

    def test_removing_an_allowed_line_a_has_differs(self):
        self.assertTrue(differs(B, [l for l in B if l != SPLIT_CONST]))


# ---------------------------------------------------------------------------
# Simplifier timing
# ---------------------------------------------------------------------------

CT, WT = 0.10, 0.03          # devcompare's default thresholds
IDS = [f"{w}/thy.t{i}" for w in ("conv/std_ss", "asm/gvs", "heavy/fs")
       for i in range(40)]
SLOW = "asm/gvs/thy.t7"


def samples(pairs, slow=None, factor=1.0, noise=0.03, seed=1):
    """Per-pair (A, B) per-call seconds for IDS: each case has its own
    base cost, each sample its own noise; `slow` is `factor` slower on B."""
    rng = random.Random(seed)
    base = {c: rng.uniform(1e-4, 5e-2) for c in IDS}

    def one(side):
        return {c: base[c] * rng.uniform(1 - noise, 1 + noise) *
                (factor if side == "B" and c == slow else 1.0)
                for c in IDS}
    return [(one("A"), one("B")) for _ in range(pairs)]


def judge(slow=None, factor=1.0, noise=0.03, seed=1, confirm_noise=None):
    """Screen in 5 pairs, confirm what's flagged in 10 fresh pairs."""
    screen = compare_timings(samples(5, slow, factor, noise, seed), CT, WT)
    ids = to_confirm(screen)
    confirm = None
    if ids:
        n = noise if confirm_noise is None else confirm_noise
        confirm = compare_timings(
            [({c: a[c] for c in ids}, {c: b[c] for c in ids})
             for a, b in samples(10, slow, factor, n, seed + 1)], CT, WT)
    v = verdicts(screen, confirm, CT, WT)
    return screen, v, timing_outcome({"problems": [], "verdicts": v})


class SimplifierTiming(unittest.TestCase):
    def test_one_slower_case_among_unchanged_ones_is_a_regression(self):
        screen, v, outcome = judge(slow=SLOW, factor=1.25)
        self.assertEqual(v["cases"], {SLOW: "regressed"})
        self.assertFalse(screen["workloads"]["asm/gvs"]["flagged"])
        self.assertEqual(outcome, (True, False))

    def test_unchanged_calls_with_noise_pass(self):
        for seed in range(20):
            _, v, outcome = judge(noise=0.05, seed=seed)
            self.assertEqual(outcome, (False, False), (seed, v))

    def test_slowdown_below_threshold_is_not_flagged(self):
        _, v, outcome = judge(slow=SLOW, factor=1.05)
        self.assertEqual(v["cases"], {})
        self.assertEqual(outcome, (False, False))

    def test_workload_wide_slowdown_is_a_workload_regression(self):
        rng = random.Random(3)
        pairs = [(a, {c: t * (1.05 if c.startswith("heavy/") else 1) *
                      rng.uniform(0.995, 1.005) for c, t in a.items()})
                 for a, _ in samples(5, noise=0.005)]
        screen = compare_timings(pairs, CT, WT)
        self.assertTrue(screen["workloads"]["heavy/fs"]["flagged"])
        self.assertFalse(any(r["flagged"]
                             for r in screen["cases"].values()))
        self.assertEqual(to_confirm(screen),
                         sorted(c for c in IDS if c.startswith("heavy/")))

    def test_flagged_case_that_is_unchanged_on_confirmation_clears(self):
        screen = compare_timings(samples(5, SLOW, 1.25), CT, WT)
        confirm = compare_timings(samples(10), CT, WT)
        v = verdicts(screen, confirm, CT, WT)
        self.assertEqual(v["cases"], {SLOW: "cleared"})
        self.assertEqual(timing_outcome({"problems": [], "verdicts": v}),
                         (False, False))

    def test_confirmation_slower_only_at_the_median_is_inconclusive(self):
        screen = compare_timings(samples(5, SLOW, 1.25), CT, WT)
        confirm_pairs = samples(10, SLOW, 1.25)
        a, b = confirm_pairs[0]
        confirm_pairs[0] = (a, dict(b, **{SLOW: a[SLOW] * 0.9}))
        v = verdicts(screen, compare_timings(confirm_pairs, CT, WT), CT, WT)
        self.assertEqual(v["cases"], {SLOW: "noisy"})
        self.assertEqual(timing_outcome({"problems": [], "verdicts": v}),
                         (False, True))

    def test_failed_confirmation_is_inconclusive(self):
        screen = compare_timings(samples(5, SLOW, 1.25), CT, WT)
        v = verdicts(screen, None, CT, WT)
        self.assertEqual(v["cases"], {SLOW: "unconfirmed"})
        self.assertEqual(timing_outcome({"problems": [], "verdicts": v}),
                         (False, True))

    def test_problems_make_timing_inconclusive(self):
        self.assertEqual(timing_outcome({"problems": ["A pair 1: x"]}),
                         (False, True))


BENCH_OUT = """BEGIN conv/std_ss/list.A
IN conv/std_ss/list.A t1
OUT conv/std_ss/list.A |- %%genvar%%3 = T
TIME conv/std_ss/list.A 8 0.032
AFTER conv/std_ss/list.A |- %%genvar%%5 = T
BEGIN asm/gvs/list.B
IN asm/gvs/list.B g1
OUT asm/gvs/list.B GOALS 0  THM |- p
TIME asm/gvs/list.B 1 0.5
AFTER asm/gvs/list.B GOALS 0  THM |- p
DONE 2
"""


def run(text=BENCH_OUT, exit=0):
    return parse_bench(text, exit)


class BenchRuns(unittest.TestCase):
    EXPECTED = ["asm/gvs/list.B", "conv/std_ss/list.A"]

    def test_parse_gives_per_call_seconds(self):
        r = run()
        self.assertTrue(r.complete)
        self.assertEqual(r.seconds, {"conv/std_ss/list.A": 0.004,
                                     "asm/gvs/list.B": 0.5})
        self.assertEqual(run_problems([("A", 1, r)], self.EXPECTED), [])

    def test_crashed_process_is_a_problem(self):
        r = run(BENCH_OUT.split("BEGIN asm")[0] + "BEGIN asm/gvs/list.B\n",
                exit=1)
        self.assertFalse(r.complete)
        problems = run_problems([("B", 2, r)], self.EXPECTED)
        self.assertIn("B pair 2: incomplete (exit 1, last case begun "
                      "asm/gvs/list.B)", problems)
        self.assertIn("B pair 2: 1 cases without a time, e.g. asm/gvs/list.B",
                      problems)

    def test_missing_done_is_incomplete_even_with_exit_0(self):
        self.assertFalse(run(BENCH_OUT.replace("DONE 2\n", "")).complete)

    def test_done_count_must_match_timed_cases(self):
        self.assertFalse(run(BENCH_OUT.replace("DONE 2", "DONE 3")).complete)

    def test_missing_case_is_a_problem(self):
        problems = run_problems([("A", 1, run())],
                                self.EXPECTED + ["goal/simp/list.C"])
        self.assertEqual(problems, ["A pair 1: 1 cases without a time, e.g. "
                                    "goal/simp/list.C"])

    def test_outcome_parity(self):
        b = run(BENCH_OUT.replace("GOALS 0  THM |- p", "GOALS 1 x"))
        a2 = run(BENCH_OUT.replace("%%genvar%%3", "%%genvar%%9"))
        p = parity([("A", 1, run()), ("A", 2, a2), ("B", 1, b)])
        self.assertEqual(p["outcome_differs"], ["asm/gvs/list.B"])
        self.assertEqual(p["nondeterministic"], [])

    def test_outcome_varying_between_a_runs_is_nondeterministic(self):
        a2 = run(BENCH_OUT.replace("THM |- p", "THM |- q"))
        p = parity([("A", 1, run()), ("A", 2, a2), ("B", 1, run())])
        self.assertEqual(p["nondeterministic"], ["asm/gvs/list.B"])
        self.assertEqual(p["outcome_differs"], [])

    def test_b_varying_away_from_a_stable_a_is_a_behaviour_difference(self):
        b1 = run(BENCH_OUT.replace("THM |- p", "THM |- q"))
        b2 = run(BENCH_OUT.replace("THM |- p", "THM |- r"))
        p = parity([("A", 1, run()), ("B", 1, b1), ("A", 2, run()),
                    ("B", 2, b2)])
        self.assertEqual(p["outcome_differs"], ["asm/gvs/list.B"])
        self.assertEqual(p["nondeterministic"], [])

    def test_one_b_run_differing_is_a_behaviour_difference(self):
        b2 = run(BENCH_OUT.replace("THM |- p", "THM |- q"))
        p = parity([("A", 1, run()), ("B", 1, run()), ("A", 2, run()),
                    ("B", 2, b2)])
        self.assertEqual(p["outcome_differs"], ["asm/gvs/list.B"])

    def test_different_input_is_reported(self):
        b = run(BENCH_OUT.replace("IN conv/std_ss/list.A t1",
                                  "IN conv/std_ss/list.A t2"))
        p = parity([("A", 1, run()), ("B", 1, b)])
        self.assertEqual(p["input_differs"], ["conv/std_ss/list.A"])

    def test_malformed_line_is_a_problem_not_a_crash(self):
        r = run(BENCH_OUT.replace("TIME asm/gvs/list.B 1 0.5",
                                  "TIME asm/gvs/list.B 1 0."
                                  "\nTIME asm/gvs/list.B 1"))
        self.assertFalse(r.complete)
        self.assertTrue(any("malformed line" in p for p in
                            run_problems([("A", 1, r)], self.EXPECTED)))

    def test_non_positive_or_infinite_time_is_malformed(self):
        for bad in ("TIME asm/gvs/list.B -1 -0.5", "TIME asm/gvs/list.B 1 inf",
                    "TIME asm/gvs/list.B 0 0.5", "TIME asm/gvs/list.B 1 nan"):
            r = run(BENCH_OUT.replace("TIME asm/gvs/list.B 1 0.5", bad))
            self.assertFalse(r.complete, bad)
            self.assertTrue(any("malformed line" in e for e in r.errors), bad)

    def test_outcome_changed_after_the_timed_calls_is_a_problem(self):
        r = run(BENCH_OUT.replace("AFTER asm/gvs/list.B GOALS 0  THM |- p",
                                  "AFTER asm/gvs/list.B EXN UNCHANGED"))
        self.assertFalse(r.complete)
        self.assertEqual(r.errors, ["1 cases whose outcome after the timed "
                                    "calls differs, e.g. asm/gvs/list.B"])

    def test_timed_case_without_outcome_is_incomplete(self):
        r = run(BENCH_OUT.replace("OUT asm/gvs/list.B GOALS 0  THM |- p\n",
                                  ""))
        self.assertFalse(r.complete)
        self.assertIn("A pair 1: 1 timed cases without IN, OUT or AFTER, "
                      "e.g. asm/gvs/list.B",
                      run_problems([("A", 1, r)], self.EXPECTED))

    def test_timed_calls_on_another_path_are_a_problem(self):
        r = run(BENCH_OUT.replace("TIME asm/gvs/list.B 1 0.5",
                                  "PATH asm/gvs/list.B").replace("DONE 2",
                                                                 "DONE 1"))
        self.assertFalse(r.complete)
        self.assertIn("A pair 1: timed calls of asm/gvs/list.B took another "
                      "path than the untimed call",
                      run_problems([("A", 1, r)], ["conv/std_ss/list.A"]))

    def test_cases_failing_parity_are_left_out_of_the_timing(self):
        b = run(BENCH_OUT.replace("GOALS 0  THM |- p", "GOALS 1 x"))
        runs = [("A", 1, run()), ("B", 1, b)]
        excluded = {c for v in parity(runs).values() for c in v}
        (a1, b1), = timing_samples(runs, excluded)
        self.assertEqual(set(a1), {"conv/std_ss/list.A"})
        self.assertEqual(set(b1), {"conv/std_ss/list.A"})

    def test_confirmation_outcome_change_is_found(self):
        changed = run(BENCH_OUT.replace("THM |- p", "THM |- q"))
        self.assertEqual(path_changes([("B", 1, changed)], run()),
                         ["asm/gvs/list.B"])
        self.assertEqual(path_changes([("A", 1, run()), ("B", 1, run())],
                                      run()), [])

    def test_nothing_left_to_time_is_inconclusive_not_a_crash(self):
        b = run(BENCH_OUT.replace("IN conv/std_ss/list.A t1",
                                  "IN conv/std_ss/list.A t2")
                .replace("IN asm/gvs/list.B g1", "IN asm/gvs/list.B g2"))
        runs = [(s, i, run() if s == "A" else b)
                for i in range(1, 4) for s in "AB"]
        args = Namespace(pairs=3, confirm_pairs=6, case_threshold=CT,
                         workload_threshold=WT)
        with tempfile.TemporaryDirectory() as d, \
                mock.patch.object(devcompare, "bench_pairs",
                                  lambda *a: runs):
            t = devcompare.measure_simplifier({}, Path(d), args)
        self.assertEqual(t["problems"], ["no case left to time: all 2 "
                                         "cases differ between runs"])
        self.assertEqual(timing_outcome(t), (False, True))

    def test_proof_replay_left_open_on_a_is_reported(self):
        text = BENCH_OUT.replace("DONE 2", "") + (
            "BEGIN proof/list.C\nIN proof/list.C g\n"
            "OUT proof/list.C GOALS 1 x THM |- c\n"
            "TIME proof/list.C 1 0.5\nAFTER proof/list.C GOALS 1 x THM |- c\n"
            "DONE 3\n")
        runs = [(s, i, run(text)) for i in range(1, 4) for s in "AB"]
        args = Namespace(pairs=3, confirm_pairs=6, case_threshold=CT,
                         workload_threshold=WT)
        with tempfile.TemporaryDirectory() as d, \
                mock.patch.object(devcompare, "bench_pairs",
                                  lambda *a: runs):
            t = devcompare.measure_simplifier({}, Path(d), args)
        self.assertEqual(t["unproved_replays"], ["proof/list.C"])
        self.assertEqual(t["problems"], [])


class PairScheduling(unittest.TestCase):
    def test_processes_of_a_pair_start_together(self):
        starts, lock = {}, threading.Lock()

        def fake_run_bench(clone, side, outfile, only, args):
            with lock:
                starts[outfile.stem] = time.monotonic()
            time.sleep(0.05 if side == "A" else 0.15)
            return run()

        with tempfile.TemporaryDirectory() as d, \
                mock.patch.object(devcompare, "run_bench", fake_run_bench):
            runs = devcompare.bench_pairs({"A": None, "B": None}, 4, Path(d),
                                          None, Namespace(jobs=3))
        self.assertEqual(len(runs), 8)
        for i in range(1, 5):
            self.assertLess(abs(starts[f"A{i}"] - starts[f"B{i}"]), 0.04)
        # --jobs 3 runs one pair at a time: pair i+1 starts after pair i.
        for i in range(1, 4):
            self.assertGreater(starts[f"A{i + 1}"], starts[f"B{i}"] + 0.1)


if __name__ == "__main__":
    unittest.main()
