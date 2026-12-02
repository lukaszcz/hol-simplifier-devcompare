"""Tests for devcompare: python3 -m unittest"""

import json
import math
import os
import random
import subprocess
import tempfile
import threading
import time
import unittest
from argparse import Namespace
from pathlib import Path
from unittest import mock

import devcompare
from devcompare import (BenchRun, anchors, classify_dump, confirm_timings,
                        parse_bench, parity, path_changes, run_problems,
                        screen_timings, t_sf, timing_outcome, to_confirm,
                        verdicts)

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
LABELS = ["A1", "A2", "A3", "A4", "B1", "B2", "B3"]


def build_costs(seed, slow=(), factor=1.0, build_sd=0.01, tau=0.004,
                outlier_sd=0.0, outliers=(SLOW,)):
    """Per-call seconds of each case in each build: a base cost per case,
    a shift per build shared by all its cases, a smaller one (sd tau) per
    build and case, larger (sd outlier_sd) for `outliers`; the cases in `slow`
    are `factor` slower in B builds."""
    rng = random.Random(seed)
    base = {c: rng.uniform(1e-4, 5e-2) for c in IDS}
    shift = {l: rng.gauss(0, build_sd) for l in LABELS}
    return {l: {c: base[c] * math.exp(shift[l] + rng.gauss(0, tau) +
                                      (rng.gauss(0, outlier_sd)
                                       if c in outliers else 0.0))
                * (factor if l[0] == "B" and c in slow else 1.0)
                for c in IDS} for l in LABELS}


def rounds(costs, n, seed, ids=IDS, noise=0.02, proc_sd=0.022, ctx=0.0):
    """n rounds of one process per build: a load factor per round, a
    shift per process (2.2% measured), noise per sample, and for the first
    five cases a per-process offset (sd ctx) from what ran before them."""
    rng = random.Random(seed)
    runs = []
    for i in range(1, n + 1):
        load = math.exp(rng.gauss(0, 0.05))
        for l in LABELS:
            proc = load * math.exp(rng.gauss(0, proc_sd))
            runs.append((l, i, BenchRun(exit=0, complete=True, seconds={
                c: costs[l][c] * proc * math.exp(
                    rng.gauss(0, noise)
                    + (rng.gauss(0, ctx) if c in IDS[:5] else 0.0))
                for c in ids})))
    return runs


def check(costs, seed=1, noise=0.02, ctx=0.0, ids=IDS):
    """Screen in 5 rounds, confirm the candidates in 20 fresh rounds."""
    sruns = rounds(costs, 5, seed, ids, noise=noise, ctx=ctx)
    screen = screen_timings(sruns, ids)
    cands, wls = to_confirm(screen)
    anch = anchors(screen, {c: 1 for c in ids})
    confirm = None
    if cands:
        confirm = confirm_timings(
            rounds(costs, 20, seed + 1000, sorted(set(cands) | set(anch)),
                   noise=noise, ctx=ctx), cands, wls, screen["noise"], anch,
            sruns)
    v = verdicts(screen, confirm, 0.05)
    return v, timing_outcome({"problems": [], "verdicts": v})


class SimplifierTiming(unittest.TestCase):
    def test_anchors_use_distinct_inputs_when_possible(self):
        screen = {"members": {"a": ["a/x", "a/y"], "b": ["b/x"]}}
        self.assertEqual(anchors(screen, {"a/x": 9, "a/y": 1, "b/x": 1}),
                         ["a/y", "b/x"])
        self.assertEqual(anchors(screen, {"a/x": 9, "a/y": 10, "b/x": 1}),
                         ["a/y", "b/x"])

    def test_no_measured_noise_is_no_evidence_either_way(self):
        se, df, p = devcompare.t_test(0.1, [(0.0, 4), (0.0, 9)], 0.5)
        self.assertEqual(p, 1.0)
        self.assertEqual(devcompare.sensitivity(
            {"ratio": 1.1, "se": se, "df": df}, 0.01),
            {"upper": math.inf, "detectable": math.inf})

    def test_identical_builds_per_side_measure_no_noise(self):
        t = devcompare.test_suite({"A1": [math.log(0.001)] * 5,
                                   "A2": [math.log(0.001)] * 5,
                                   "A3": [math.log(0.001)] * 5,
                                   "B1": [math.log(0.002)] * 5,
                                   "B2": [math.log(0.002)] * 5})
        self.assertEqual((t["se"], t["p"]), (None, 1.0))

    def test_unusable_numeric_options_are_rejected(self):
        for opt, val in (("--bench-timeout", "inf"), ("--alpha", "5e-324")):
            with mock.patch("sys.argv", ["devcompare", "--report", "r",
                                         opt, val]), \
                    mock.patch("sys.stderr"), self.assertRaises(SystemExit):
                devcompare.main()

    def test_tiny_alpha_gives_an_unbounded_detectable_slowdown(self):
        s = devcompare.sensitivity({"ratio": 1.0, "se": 0.05, "df": 1}, 1e-12)
        self.assertEqual(s["detectable"], math.inf)
        self.assertEqual(devcompare.pct(s["detectable"]), "unknown")

    def test_t_distribution_tail(self):
        for t, df, p in ((2.132, 4, 0.05), (3.579, 19, 0.001), (0, 7, 0.5),
                         (-2.132, 4, 0.95)):
            self.assertAlmostEqual(t_sf(t, df), p, places=4)

    def test_unchanged_builds_rarely_fail_despite_shifts(self):
        # alpha = 0.05 bounds how often an unchanged B is reported slower.
        failed = [seed for seed in range(100)
                  if check(build_costs(seed, build_sd=0.01), seed)[1][0]]
        self.assertLessEqual(len(failed), 5, failed)

    def test_cases_varying_more_between_builds_are_rarely_reported(self):
        for outliers in ((SLOW,), IDS[40:50]):
            fails = [s for s in range(100)
                     if check(build_costs(s, outlier_sd=0.05,
                                          outliers=outliers), seed=s)[1][0]]
            self.assertLessEqual(len(fails), 5, (outliers, fails))

    def test_slower_anchor_with_one_other_anchor_is_a_regression(self):
        ids = IDS[:80]
        for slow, level, unit in ((ids[40:], "workloads", "asm/gvs"),
                                  ([ids[40]], "cases", ids[40])):
            costs = build_costs(4, slow=slow, factor=1.1)
            for c in ids[41:]:
                for l in LABELS:
                    costs[l][c] = max(costs[l][c], 2 * costs[l][ids[40]])
            v, _ = check(costs, seed=4, ids=ids)
            self.assertEqual(v[level].get(unit), "regressed")

    def test_order_effects_varying_by_process_are_rarely_reported(self):
        fails = [s for s in range(100)
                 if check(build_costs(s), seed=s, ctx=0.25)[1][0]]
        self.assertLessEqual(len(fails), 5, fails)

    def test_more_build_spread_never_makes_a_case_look_slower(self):
        noise = devcompare.Noise(4, 3, 0.015 ** 2, 5, 0.0,
                                 {"cases": 0.004 ** 2},
                                 {"cases": 30.0})
        s = devcompare.UnitStats(0.0, 0.03, 0.0001, 0.0001, 0.0, 24)
        ps = [devcompare.test_slower(s, noise, "cases", noise.sg2, s.v, ex)
              for ex in (0.0, 1e-5, 1e-4, 1e-3, 1e-2)]
        self.assertEqual([t["p"] for t in ps], sorted(t["p"] for t in ps))
        det = [devcompare.sensitivity(t, 1e-5)["detectable"] for t in ps]
        self.assertEqual(det, sorted(det))

    def test_one_case_slower_by_less_than_ten_percent_is_a_regression(self):
        v, outcome = check(build_costs(1, {SLOW}, 1.07))
        self.assertEqual(v, {"suite": {}, "workloads": {},
                             "cases": {SLOW: "regressed"}})
        self.assertEqual(outcome, (True, False))

    def test_slowdown_spread_over_a_workload_is_a_regression(self):
        heavy = {c for c in IDS if c.startswith("heavy/")}
        v, _ = check(build_costs(2, heavy, 1.04, build_sd=0.004))
        self.assertEqual(v["workloads"].get("heavy/fs"), "regressed")

    def test_run_wide_speedup_leaves_an_unchanged_case_unflagged(self):
        faster = set(IDS) - {SLOW}
        v, outcome = check(build_costs(3, faster, 0.95))
        self.assertEqual(outcome, (False, False), v)

    def test_case_rerun_for_its_workload_can_be_unresolved(self):
        t = {"A": 1, "B": 1.03, "ratio": 1.03, "se": 0.01, "df": 9}
        screen = {"suite": dict(t, p=0.5),
                  "workloads": {"w": dict(t, p=0.001)},
                  "cases": {f"w/{i}": dict(t, p=0.5) for i in range(100)}}
        screen["cases"]["w/0"]["p"] = 0.02
        v = verdicts(screen, {"workloads": {},
                              "cases": {"w/0": dict(t, p=0.03)}}, 0.05)
        self.assertEqual(v["cases"], {"w/0": "unresolved"})

    def test_problems_make_timing_inconclusive(self):
        self.assertEqual(timing_outcome({"problems": ["A1 round 1: x"]}),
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
        self.assertEqual(run_problems([("A1", 1, r)], self.EXPECTED), [])

    def test_crashed_process_is_a_problem(self):
        r = run(BENCH_OUT.split("BEGIN asm")[0] + "BEGIN asm/gvs/list.B\n",
                exit=1)
        self.assertFalse(r.complete)
        problems = run_problems([("B1", 2, r)], self.EXPECTED)
        self.assertIn("B1 round 2: incomplete (exit 1, last case begun "
                      "asm/gvs/list.B)", problems)
        self.assertIn("B1 round 2: 1 cases without a time, e.g. asm/gvs/list.B",
                      problems)

    def test_missing_done_is_incomplete_even_with_exit_0(self):
        self.assertFalse(run(BENCH_OUT.replace("DONE 2\n", "")).complete)

    def test_done_count_must_match_timed_cases(self):
        self.assertFalse(run(BENCH_OUT.replace("DONE 2", "DONE 3")).complete)

    def test_missing_case_is_a_problem(self):
        problems = run_problems([("A1", 1, run())],
                                self.EXPECTED + ["goal/simp/list.C"])
        self.assertEqual(problems, ["A1 round 1: 1 cases without a time, e.g. "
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

    def test_input_varying_between_a_runs_is_nondeterministic(self):
        a2 = run(BENCH_OUT.replace("IN conv/std_ss/list.A t1",
                                   "IN conv/std_ss/list.A t2"))
        p = parity([("A", 1, run()), ("A", 2, a2), ("B", 1, run())])
        self.assertEqual(p["nondeterministic"], ["conv/std_ss/list.A"])
        self.assertEqual(p["input_differs"], [])

    def test_b_input_differing_from_a_is_reported_when_a_outcome_varies(self):
        a2 = run(BENCH_OUT.replace("THM |- p", "THM |- q"))
        b = run(BENCH_OUT.replace("IN asm/gvs/list.B g1", "IN asm/gvs/list.B g2"))
        p = parity([("A", 1, run()), ("A", 2, a2), ("B", 1, b)])
        self.assertEqual(p["input_differs"], ["asm/gvs/list.B"])
        self.assertEqual(p["nondeterministic"], [])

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
                            run_problems([("A1", 1, r)], self.EXPECTED)))

    def test_record_without_payload_is_malformed(self):
        for line in ("OUT asm/gvs/list.B GOALS 0  THM |- p",
                     "AFTER asm/gvs/list.B GOALS 0  THM |- p",
                     "IN asm/gvs/list.B g1"):
            for payload in ("", "   "):
                r = run(BENCH_OUT.replace(line, line.split(" ")[0] +
                                          " asm/gvs/list.B" + payload))
                self.assertFalse(r.complete, line)
                self.assertTrue(any("malformed line" in e for e in r.errors),
                                line)

    def test_unusable_or_repeated_time_record_is_malformed(self):
        for bad in ("TIME asm/gvs/list.B " + "9" * 400 + " 0.5",
                    "TIME asm/gvs/list.B 8 5e-324",
                    "TIME asm/gvs/list.B 1 1e7",
                    "TIME asm/gvs/list.B 1 0.5\nTIME asm/gvs/list.B 1 0.5"):
            r = run(BENCH_OUT.replace("TIME asm/gvs/list.B 1 0.5", bad))
            self.assertFalse(r.complete, bad)
            self.assertTrue(any("malformed line" in e for e in r.errors), bad)
            if "\n" not in bad:
                self.assertNotIn("asm/gvs/list.B", r.seconds, bad)

    def test_record_after_done_is_malformed(self):
        for extra in ("DONE 2", "BEGIN x/y"):
            r = run(BENCH_OUT + extra + "\n")
            self.assertFalse(r.complete, extra)
            self.assertTrue(any("malformed line" in e for e in r.errors),
                            extra)

    def test_repeated_record_is_malformed(self):
        for line in ("OUT asm/gvs/list.B GOALS 0  THM |- p",
                     "AFTER asm/gvs/list.B GOALS 0  THM |- p",
                     "IN asm/gvs/list.B g1"):
            r = run(BENCH_OUT.replace(line, line + "\n" + line))
            self.assertFalse(r.complete, line)
            self.assertTrue(any("malformed line" in e for e in r.errors), line)

    def test_duplicate_case_id_is_incomplete(self):
        r = run(BENCH_OUT.replace("asm/gvs/list.B", "conv/std_ss/list.A"))
        self.assertFalse(r.complete)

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

    def test_case_without_time_is_incomplete(self):
        r = run(BENCH_OUT.replace("DONE 2", "BEGIN x/y\nIN x/y i\nOUT x/y o\n"
                                  "AFTER x/y o\nDONE 2"))
        self.assertFalse(r.complete)

    def test_timed_case_without_outcome_is_incomplete(self):
        r = run(BENCH_OUT.replace("OUT asm/gvs/list.B GOALS 0  THM |- p\n",
                                  ""))
        self.assertFalse(r.complete)
        self.assertIn("A1 round 1: 1 cases without all of IN, OUT, TIME and "
                      "AFTER, e.g. asm/gvs/list.B",
                      run_problems([("A1", 1, r)], self.EXPECTED))

    def test_timed_calls_on_another_path_are_a_problem(self):
        r = run(BENCH_OUT.replace("TIME asm/gvs/list.B 1 0.5",
                                  "PATH asm/gvs/list.B").replace("DONE 2",
                                                                 "DONE 1"))
        self.assertFalse(r.complete)
        self.assertIn("A1 round 1: timed calls of asm/gvs/list.B took another "
                      "path than the untimed call",
                      run_problems([("A1", 1, r)], ["conv/std_ss/list.A"]))

    def test_cases_failing_parity_are_left_out_of_the_timing(self):
        b = run(BENCH_OUT.replace("GOALS 0  THM |- p", "GOALS 1 x"))
        t = measure([(l, i, b if l[0] == "B" else run())
                     for i in range(1, 4) for l in LABELS])
        self.assertEqual(t["excluded"], ["asm/gvs/list.B"])
        self.assertEqual(list(t["screen"]["cases"]), ["conv/std_ss/list.A"])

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
        t = measure([(l, i, run() if l[0] == "A" else b)
                     for i in range(1, 4) for l in LABELS])
        self.assertEqual(t["problems"], ["no case left to time: all 2 "
                                         "cases differ between runs"])
        self.assertEqual(timing_outcome(t), (False, True))

    def test_proof_replay_left_open_on_any_a_run_is_reported(self):
        def text(goals):
            return BENCH_OUT.replace("DONE 2", "") + (
                f"BEGIN proof/list.C\nIN proof/list.C g\n"
                f"OUT proof/list.C GOALS {goals} x THM |- c\n"
                f"TIME proof/list.C 1 0.5\n"
                f"AFTER proof/list.C GOALS {goals} x THM |- c\nDONE 3\n")
        for open_in in ("A2-3", "A1-0"):
            with self.subTest(open_in=open_in):
                t = measure([(l, i, run(text(int(open_in == f"{l}-{i}"))))
                             for i in range(1, 4) for l in LABELS],
                            calibration=run(text(int(open_in == "A1-0"))))
                self.assertEqual(t["unproved_replays"], ["proof/list.C"])
                self.assertEqual(t["problems"], [])

    def test_calls_other_than_the_calibrated_count_are_a_problem(self):
        other = run(BENCH_OUT.replace("list.A 8 0.032", "list.A 16 0.064"))
        t = measure([(l, i, other if l == "B2" else run())
                     for i in range(1, 4) for l in LABELS])
        self.assertIn("B2 round 1: 1 cases not timed over the calibrated "
                      "number of calls, e.g. conv/std_ss/list.A",
                      t["problems"])

    def test_suite_regression_stands_when_confirmation_fails(self):
        rng = random.Random(1)

        def timed(factor):
            j = lambda: factor * math.exp(rng.gauss(0, 0.01))
            return run(BENCH_OUT
                       .replace("list.A 8 0.032", f"list.A 8 {0.032 * j()}")
                       .replace("list.B 1 0.5", f"list.B 1 {0.5 * j()}"))

        t = measure([(l, i, timed(1.5 if l[0] == "B" else 1.0))
                     for i in range(1, 4) for l in LABELS],
                    confirmation=[("B1", 1, run(exit=1))])
        self.assertEqual(t["verdicts"]["suite"], {"*": "regressed"})
        self.assertTrue(any(p.startswith("confirmation: B1 round 1")
                            for p in t["problems"]), t["problems"])
        self.assertEqual(timing_outcome(t), (True, True))

    def test_outcome_difference_in_crashed_confirmation_is_behaviour(self):
        rng = random.Random(1)

        def timed(factor):
            j = lambda: factor * math.exp(rng.gauss(0, 0.01))
            return run(BENCH_OUT
                       .replace("list.A 8 0.032", f"list.A 8 {0.032 * j()}")
                       .replace("list.B 1 0.5", f"list.B 1 {0.5 * j()}"))

        b = run(BENCH_OUT.replace("GOALS 0  THM |- p", "GOALS 1 x"), exit=1)
        t = measure([(l, i, timed(1.5 if l[0] == "B" else 1.0))
                     for i in range(1, 4) for l in LABELS],
                    confirmation=[("B1", 1, b)])
        self.assertEqual(t["parity"]["outcome_differs"], ["asm/gvs/list.B"])

    def test_changed_input_before_a_crash_is_a_behaviour_difference(self):
        b = run(BENCH_OUT.replace("IN asm/gvs/list.B g1", "IN asm/gvs/list.B g2")
                .split("OUT asm/gvs/list.B")[0], exit=1)
        t = measure([(l, i, b if l[0] == "B" else run())
                     for i in range(1, 4) for l in LABELS])
        self.assertEqual(t["parity"]["input_differs"], ["asm/gvs/list.B"])

    def test_case_differing_in_confirmation_leaves_the_screening_tests(self):
        rng = random.Random(1)

        def timed(factor_b):
            j = lambda: math.exp(rng.gauss(0, 0.01))
            return run(BENCH_OUT
                       .replace("list.A 8 0.032", f"list.A 8 {0.032 * j()}")
                       .replace("list.B 1 0.5",
                                f"list.B 1 {0.5 * factor_b * j()}"))

        b = run(BENCH_OUT.replace("GOALS 0  THM |- p", "GOALS 1 x"))
        t = measure([(l, i, timed(3.0 if l[0] == "B" else 1.0))
                     for i in range(1, 4) for l in LABELS],
                    confirmation=[(l, i, b if l[0] == "B" else run())
                                  for i in range(1, 4) for l in LABELS])
        self.assertEqual(t["excluded"], ["asm/gvs/list.B"])
        self.assertEqual(sorted(t["screen"]["cases"]),
                         ["conv/std_ss/list.A"])
        self.assertNotIn("*", t["verdicts"]["suite"])

    def test_proof_replay_left_open_in_confirmation_is_reported(self):
        rng = random.Random(1)

        def text(factor_b=1.0, goals=0):
            j = lambda: math.exp(rng.gauss(0, 0.01))
            return run(BENCH_OUT.replace("DONE 2", "")
                       .replace("list.A 8 0.032", f"list.A 8 {0.032 * j()}")
                       .replace("list.B 1 0.5", f"list.B 1 {0.5 * j()}") + (
                f"BEGIN proof/list.C\nIN proof/list.C g\n"
                f"OUT proof/list.C GOALS {goals} x THM |- c\n"
                f"TIME proof/list.C 1 {0.5 * factor_b * j()}\n"
                f"AFTER proof/list.C GOALS {goals} x THM |- c\nDONE 3\n"))

        t = measure([(l, i, text(3.0 if l[0] == "B" else 1.0))
                     for i in range(1, 4) for l in LABELS],
                    calibration=text(),
                    confirmation=[(l, i, text(goals=int((l, i) == ("A2", 1))))
                                  for i in range(1, 4) for l in LABELS])
        self.assertIn("proof/list.C", t["anchors"] + list(t["screen"]["cases"]))
        self.assertEqual(t["unproved_replays"], ["proof/list.C"])

    def test_hol_that_cannot_start_is_an_incomplete_run(self):
        with tempfile.TemporaryDirectory() as d:
            r = devcompare.run_bench(Path(d), Path(d) / "A1-1.out", None,
                                     None, Namespace(target_ms=25,
                                                     bench_timeout=60))
        self.assertFalse(r.complete)
        self.assertEqual(r.exit, -1)

    def test_outcome_difference_is_reported_when_another_run_crashed(self):
        b = run(BENCH_OUT.replace("GOALS 0  THM |- p", "GOALS 1 x"))
        t = measure([(l, i, run(exit=1) if (l, i) == ("B2", 3)
                      else b if l[0] == "B" else run())
                     for i in range(1, 4) for l in LABELS])
        self.assertTrue(t["problems"])
        self.assertEqual(t["parity"]["outcome_differs"], ["asm/gvs/list.B"])

    def test_outcome_difference_counts_when_every_b_run_crashed_later(self):
        b = run(BENCH_OUT.replace("OUT conv/std_ss/list.A |- %%genvar%%3 = T",
                                  "OUT conv/std_ss/list.A |- F")
                .replace("AFTER conv/std_ss/list.A |- %%genvar%%5 = T",
                         "AFTER conv/std_ss/list.A |- F")
                .split("BEGIN asm/gvs/list.B")[0], exit=1)
        t = measure([(l, i, b if l[0] == "B" else run())
                     for i in range(1, 4) for l in LABELS])
        self.assertEqual(t["parity"]["outcome_differs"],
                         ["conv/std_ss/list.A"])

    def test_case_differing_between_calibration_and_screening_is_left_out(
            self):
        cal = run(BENCH_OUT.replace("GOALS 0  THM |- p", "GOALS 1 x"))
        t = measure([(l, i, run()) for i in range(1, 4) for l in LABELS],
                    calibration=cal)
        self.assertEqual(t["parity"]["nondeterministic"], ["asm/gvs/list.B"])
        self.assertEqual(t["excluded"], ["asm/gvs/list.B"])

    def test_clone_built_without_keep_gets_no_reuse_marker(self):
        with tempfile.TemporaryDirectory() as d:
            dest = Path(d) / "c"
            (dest / "tools").mkdir(parents=True)
            (dest / "tools" / "smart-configure.sml").write_text("")
            new = []
            with mock.patch.object(devcompare, "git"), \
                    mock.patch.object(devcompare, "run",
                                      lambda *a, **k: (0, 1.0)):
                for keep in (False, True):
                    devcompare.build_side(
                        Namespace(work=Path(d), main_repo=Path(d), jobs=1,
                                  keep=keep), "B1", "abc", dest,
                        dest / "tools" / "smart-configure.sml", Path(d), new)
                    self.assertEqual((dest / devcompare.MARKER).exists(),
                                     keep)
        self.assertEqual(new, [dest, dest])

    def test_command_that_cannot_start_fails_without_raising(self):
        with tempfile.TemporaryDirectory() as d:
            rc, _ = devcompare.run([str(Path(d) / "missing")], d,
                                   Path(d) / "log")
            self.assertIn("cannot run", (Path(d) / "log").read_text())
        self.assertEqual(rc, -1)

    def test_a_failed_run_leaves_no_earlier_results(self):
        with tempfile.TemporaryDirectory() as d:
            repo, report = Path(d) / "repo", Path(d) / "report"
            for cmd in (["init", "-q", str(repo)],
                        ["-C", str(repo), "-c", "user.name=t", "-c",
                         "user.email=t@t", "commit", "-q", "--allow-empty",
                         "-m", "x"]):
                subprocess.run(["git", *cmd], check=True)
            report.mkdir()
            (report / "bench" / "confirm").mkdir(parents=True)
            (report / "theory-diffs").mkdir()
            (report / "logs").mkdir()
            old = ("timing.json", "timing-cases.csv", "REPORT.md",
                   "corpus.diff", "corpus-A.out", "corpus-B.out",
                   "bench/confirm/A1-1.out", "logs/A1-build.log",
                   "theory-diffs/x.diff")
            for f in old:
                (report / f).write_text("earlier run\n")
            with mock.patch("sys.argv", ["devcompare", "--report", str(report),
                                         "--repo", str(repo), "--base", "HEAD",
                                         "--work", str(Path(d) / "work")]), \
                    mock.patch.object(devcompare, "plan_builds",
                                      side_effect=devcompare.HarnessError("x")):
                self.assertEqual(devcompare.main(), 4)
            self.assertEqual([f for f in old if (report / f).exists()], [])

    def test_sequence_in_a_reused_report(self):
        for location in ("external", "report", "alias", "default", "cycle"):
            with self.subTest(location=location), \
                    tempfile.TemporaryDirectory() as d:
                root = Path(d)
                repo, report = root / "repo", root / "report"
                report.mkdir()
                report_seq = report / "build-sequence"
                external_seq = root / "custom-sequence"
                sequence = "src/bool\n"
                if location in ("external", "default", "cycle"):
                    external_seq.write_text(sequence)
                    seq = external_seq
                    if location == "external":
                        report_seq.write_text(devcompare.SRC_SEQUENCE)
                    elif location == "cycle":
                        report_seq.symlink_to(report_seq.name)
                    else:
                        report_seq.symlink_to(external_seq)
                else:
                    report_seq.write_text(sequence)
                    seq = report_seq
                    if location == "alias":
                        external_seq.symlink_to(report_seq)
                        seq = external_seq
                argv = ["devcompare", "--report", str(report), "--repo",
                        str(repo), "--base", "HEAD"]
                if location != "default":
                    argv += ["--seq", str(seq)]
                with mock.patch("sys.argv", argv), \
                        mock.patch.object(devcompare, "git", side_effect=[
                            str(repo), str(repo / ".git"), "a", "b"]), \
                        mock.patch.object(devcompare, "plan_builds",
                                          side_effect=devcompare.HarnessError(
                                              "stop before building")) as plan:
                    self.assertEqual(devcompare.main(), 4)
                self.assertEqual(seq.read_text(), sequence)
                if location in ("external", "cycle"):
                    self.assertFalse(report_seq.exists())
                    self.assertFalse(report_seq.is_symlink())
                if location == "default":
                    self.assertFalse(report_seq.is_symlink())
                    self.assertEqual(plan.call_args.args[2], report_seq)
                    sequence = devcompare.SRC_SEQUENCE
                    self.assertEqual(report_seq.read_text(), sequence)
                else:
                    self.assertEqual(plan.call_args.args[2], seq.resolve())
                summary = json.loads((report / "summary.json").read_text())
                self.assertEqual(summary["sequence"], sequence)

    def test_proof_replay_open_before_calibration_crashes_is_reported(self):
        cal = run(BENCH_OUT.replace("DONE 2", "") + (
            "BEGIN proof/list.C\nIN proof/list.C g\n"
            "OUT proof/list.C GOALS 1 x THM |- c\n"), exit=1)
        t = measure([], calibration=cal)
        self.assertEqual(t["unproved_replays"], ["proof/list.C"])
        self.assertTrue(t["problems"])

    def test_failed_calibration_is_inconclusive(self):
        t = measure([], calibration=run(exit=1))
        self.assertEqual(t["problems"], ["calibration: A1 round 0: "
                                         "incomplete (exit 1, last case "
                                         "begun asm/gvs/list.B)"])
        self.assertEqual(timing_outcome(t), (False, True))


def measure(runs, calibration=None, confirmation=()):
    """measure_simplifier with these screening and confirmation runs."""
    cal = calibration or run()
    args = Namespace(rounds=3, confirm_rounds=3, alpha=0.05)
    with tempfile.TemporaryDirectory() as d, \
            mock.patch.object(devcompare, "run_bench",
                              lambda clone, out, only, counts, args: cal), \
            mock.patch.object(devcompare, "bench_rounds",
                              lambda *a: runs if a[3] is None
                              else list(confirmation)):
        return devcompare.measure_simplifier({"A1": None}, Path(d), args)


class BenchOrder(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("DEVCMP_TEST_HOL"),
                         "set DEVCMP_TEST_HOL to a built HOL clone")
    def test_seeded_processes_run_the_same_cases_in_different_orders(self):
        ids = ["asm/ASM_SIMP_TAC/arithmetic.DIV_SUB",
               "asm/ASM_SIMP_TAC/arithmetic.MOD_ADD_INV",
               "asm/ASM_SIMP_TAC/bool.ABS_REP_THM",
               "asm/ASM_SIMP_TAC/bool.EQ_TRANS",
               "asm/ASM_SIMP_TAC/arithmetic.transitive_monotone",
               "asm/ASM_SIMP_TAC/arithmetic.INV_PRE_LESS_EQ"]
        args = Namespace(target_ms=1, bench_timeout=600)
        with tempfile.TemporaryDirectory() as d:
            only = Path(d) / "only.txt"
            only.write_text("".join(c + "\n" for c in ids))
            runs = [devcompare.run_bench(
                Path(os.environ["DEVCMP_TEST_HOL"]).resolve(),
                Path(d) / f"{seed}.out", only, None, args, seed)
                for seed in (None, 0, 1)]
        self.assertEqual([(r.complete, r.errors) for r in runs],
                         [(True, [])] * 3)
        orders = [list(r.seconds) for r in runs]
        self.assertEqual([sorted(o) for o in orders], [sorted(ids)] * 3)
        self.assertEqual(len({tuple(o) for o in orders}), 3, orders)


class RoundScheduling(unittest.TestCase):
    def test_processes_of_a_round_start_together_one_round_at_a_time(self):
        starts, ends = {}, {}
        # Fails with BrokenBarrierError unless a round's three processes
        # are all running at once.
        barrier = threading.Barrier(3, timeout=10)

        seeds = []

        def fake_run_bench(clone, outfile, only, counts, args, seed):
            seeds.append(seed)
            barrier.wait()
            starts[outfile.stem] = time.monotonic()
            time.sleep(0.05 if clone == "A1" else 0.15)
            ends[outfile.stem] = time.monotonic()
            return run()

        with tempfile.TemporaryDirectory() as d, \
                mock.patch.object(devcompare, "run_bench", fake_run_bench):
            builds = {l: l for l in ("A1", "A2", "B1")}
            devcompare.bench_rounds(builds, 3, Path(d), None, None,
                                    Namespace())
            runs = devcompare.bench_rounds(builds, 3, Path(d), None, None,
                                           Namespace(), 3)
        self.assertEqual([(l, i) for l, i, _ in runs],
                         [(l, i) for l in ("A1", "A2", "B1")
                          for i in (1, 2, 3)])
        self.assertEqual(sorted(seeds), list(range(3, 21)))
        for i in (1, 2):
            self.assertGreaterEqual(
                starts[f"A1-{i + 1}"],
                max(ends[f"{l}-{i}"] for l in ("A1", "A2", "B1")))


class BuildPool(unittest.TestCase):
    def test_only_own_clean_clones_at_the_marked_commit_are_reused(self):
        with tempfile.TemporaryDirectory() as d:
            work, seq = Path(d) / "work", Path(d) / "seq"
            work.mkdir()
            seq.write_text("src/bool\n")
            g = lambda c, *a: subprocess.run(
                ["git", "-C", str(c), "-c", "user.name=t", "-c",
                 "user.email=t@t", *a], check=True, capture_output=True,
                text=True, env={"GIT_COMMITTER_DATE": "2000-01-01T00:00Z",
                                "PATH": os.environ["PATH"]}).stdout.strip()

            def commit(c, text):
                (c / "f").write_text(text)
                g(c, "add", "f")
                g(c, "commit", "-qm", text, "--date=2000-01-01T00:00Z")

            clones = [work / n for n in
                      ("ok", "moved", "edited", "missing", "no-execute",
                       "no-search")]
            clones += [Path(d) / "elsewhere", work]
            for c in clones:
                c.mkdir(exist_ok=True)
                g(c, "init", "-q")
                commit(c, "1")
            sha = g(work / "ok", "rev-parse", "HEAD")
            for c in clones:
                (c / devcompare.MARKER).write_text(
                    devcompare.build_marker(sha, seq))
            commit(work / "moved", "2")
            (work / "edited" / "f").write_text("2")
            (work / "link").symlink_to(Path(d) / "elsewhere")
            # a leftover directory inside the clean, marked work repository
            (work / "orphan").mkdir()
            (work / "orphan" / devcompare.MARKER).write_text(
                devcompare.build_marker(sha, seq))
            (work / "relinked").mkdir()
            g(work / "relinked", "init", "-q")
            commit(work / "relinked", "1")
            (work / "relinked" / devcompare.MARKER).symlink_to(
                work / "ok" / devcompare.MARKER)
            for c in clones + [work / "orphan", work / "relinked"]:
                hol = c / "bin" / "hol"
                hol.parent.mkdir()
                hol.touch()
                hol.chmod(0o755)
            (work / "missing" / "bin" / "hol").unlink()
            (work / "no-execute" / "bin" / "hol").chmod(0o644)
            no_search = work / "no-search" / "bin"
            (no_search / "hol").chmod(0o644)
            no_search.chmod(0)
            try:
                plan = devcompare.plan_builds(
                    Namespace(work=work, base_builds=2, head_builds=0),
                    {"A": sha, "B": sha}, seq)
            finally:
                no_search.chmod(0o755)
        self.assertEqual([(l, p.name, r) for l, _, p, r in plan],
                         [("A1", "ok", True),
                          ("A2", f"{sha[:12]}-1", False)])


if __name__ == "__main__":
    unittest.main()
