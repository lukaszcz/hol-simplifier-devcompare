#!/usr/bin/env python3
"""Compare a HOL4 branch against develop: behaviour and simplifier speed.

A development/validation aid; deliberately NOT part of the repository.

    devcompare.py --report DIR [--base REV] [--head REV] [--pairs N] ...

A (--base) defaults to `git merge-base HEAD origin/develop`, B (--head) to
HEAD, both resolved in --repo.  A and B are cloned fresh (`git clone
--shared` from the main worktree), configured and built concurrently with
the same build sequence (default: the full src/ sequence, no selftests, no
examples), each with --jobs cores.

Behaviour:

  * which theories build on each side;
  * every exported theory, theorem by theorem: theory files that are not
    byte-identical (modulo embedded parent hashes) are loaded on both sides
    and dumped structurally (parents, types, constants, axioms,
    definitions, theorems with hypotheses and oracle/axiom tags, and
    ThmSetData exports such as [simp]), then diffed; lines listed in
    ALLOWED_ADDITIONS that only B has do not count as a difference;
  * an API corpus (corpus.sml) of ordinary simplifier, tactic and
    decision-procedure calls whose results -- theorems, residual goals,
    exception messages, trace output -- are printed and diffed.  A is run
    twice; lines that differ between A's own runs are reported as
    nondeterministic and excluded;
  * the outcome of every benchmark case below, A against B; a case whose
    input or outcome differs between any two runs is left out of the
    timing.

Simplifier speed: bench.sml times simplifier calls (conversions, rules and
tactics, each with its simpset and rewrite list) on fixed inputs in the
built HOLs, as CPU seconds per call.  --pairs pairs of fresh A and B
processes run it, each pair's two processes at the same time.  A case is
flagged when the median of its per-pair B/A ratios exceeds
1 + --case-threshold and every ratio exceeds 1; a workload (the cases of
one kind of call, one call of each summed per process) and the whole suite
likewise at --workload-threshold.  Flagged cases, and every case of a
flagged workload, are run again alone in --confirm-pairs fresh pairs: what
is flagged again is a regression, what is above the threshold only at the
median is noisy.

Exit status, bits: 1 behaviour difference; 2 simplifier regression;
4 timing incomplete or inconclusive (a benchmark process failed, a case or
sample is missing, a confirmation was noisy), or harness failure.  The
report (REPORT.md, summary.json and raw evidence) goes to --report.
"""

import argparse
import concurrent.futures as cf
import hashlib
import json
import math
import os
import re
import shutil
import statistics
import subprocess
import sys
import time
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
DUMP_SML = HERE / "dump.sml"
CORPUS_INPUTS_SML = HERE / "corpus-inputs.sml"
CORPUS_SML = HERE / "corpus.sml"
BENCH_SML = HERE / "bench.sml"
SRC_SEQUENCE = """#include sequences/kernel
#include sequences/core-theories
#include sequences/more-theories
#include sequences/large-theories
"""

# Dump lines B may add to a theory A already has: HOL PR #2236 adds the
# simplifier markers Split and ExcludeX (constants, definitions and their
# userdef records).  Matched exactly, once each and only when absent from A,
# so any other change to the theory, these entries included, still counts.
ALLOWED_ADDITIONS = {
    "src/marker/marker": frozenset([
        "CONST marker ExcludeX min$fun('a,min$bool)",
        'CONST marker Split min$fun(min$bool,min$bool)',
        'THM marker definition ExcludeX_def tags[DISK_THM;] hyps[] |-'
        " A(C(bool$!:min$fun(min$fun('a,min$bool),min$bool))"
        " L(V(x:'a).A(A(C(min$=:min$fun(min$bool,min$fun(min$bool,min$bool)))"
        " A(C(marker$ExcludeX:min$fun('a,min$bool)) V(x:'a)))"
        ' C(bool$T:min$bool))))',
        'THM marker definition Split_def tags[DISK_THM;] hyps[] |-'
        ' A(C(bool$!:min$fun(min$fun(min$bool,min$bool),min$bool))'
        ' L(V(x:min$bool).A(A(C(min$=:min$fun(min$bool,min$fun(min$bool,min$bool)))'
        ' A(C(marker$Split:min$fun(min$bool,min$bool)) V(x:min$bool)))'
        ' V(x:min$bool))))',
        'SET marker userdef ADD marker.Split_def tags[DISK_THM;] hyps[] |-'
        ' A(C(bool$!:min$fun(min$fun(min$bool,min$bool),min$bool))'
        ' L(V(x:min$bool).A(A(C(min$=:min$fun(min$bool,min$fun(min$bool,min$bool)))'
        ' A(C(marker$Split:min$fun(min$bool,min$bool)) V(x:min$bool)))'
        ' V(x:min$bool))))',
        'SET marker userdef ADD marker.ExcludeX_def tags[DISK_THM;] hyps[]'
        " |- A(C(bool$!:min$fun(min$fun('a,min$bool),min$bool))"
        " L(V(x:'a).A(A(C(min$=:min$fun(min$bool,min$fun(min$bool,min$bool)))"
        " A(C(marker$ExcludeX:min$fun('a,min$bool)) V(x:'a)))"
        ' C(bool$T:min$bool))))',
    ]),
}


class HarnessError(Exception):
    pass


def log(msg):
    print(time.strftime("[%H:%M:%S] ") + msg, flush=True)


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True,
                          capture_output=True, text=True).stdout.strip()


def run(cmd, cwd, logfile, stdin=None, timeout=None):
    """Run cmd, output to logfile; return (exit code, wall seconds)."""
    t0 = time.monotonic()
    with open(logfile, "w") as out:
        try:
            p = subprocess.run(cmd, cwd=cwd, stdout=out,
                               stderr=subprocess.STDOUT,
                               stdin=stdin or subprocess.DEVNULL,
                               timeout=timeout)
            rc = p.returncode
        except subprocess.TimeoutExpired:
            out.write("\n*** devcompare: timed out\n")
            rc = -1
    return rc, time.monotonic() - t0


# ---------------------------------------------------------------------------
# Clone, configure, build
# ---------------------------------------------------------------------------

def build_side(args, side, sha, seqfile, logs):
    dest = args.work / side
    if dest.exists():
        shutil.rmtree(dest)
    git(args.work, "clone", "-q", "--shared", "--no-checkout",
        str(args.main_repo), str(dest))
    git(dest, "checkout", "-q", "--detach", sha)
    with open(dest / "tools" / "smart-configure.sml") as conf:
        rc, _ = run(["poly"], dest, logs / f"{side}-configure.log",
                    stdin=conf)
    if rc != 0:
        raise HarnessError(f"{side}: configure failed")
    cmd = ["bin/build", f"--seq={seqfile}", "-j", str(args.jobs), "-k"]
    rc, wall = run(cmd, dest, logs / f"{side}-build.log")
    return {"side": side, "dir": str(dest), "exit": rc, "wall": wall}


# ---------------------------------------------------------------------------
# Theories
# ---------------------------------------------------------------------------

HASH_RE = re.compile(rb'"[0-9a-f]{40}"')


def theory_files(root):
    """{key: (source dir, theory name, raw hash, parent-normalised hash)}"""
    out = {}
    for dat in root.rglob("*Theory.dat"):
        rel = dat.relative_to(root)
        if rel.parts[0] == ".git":
            continue
        srcdir = dat.parent
        if srcdir.name == "objs" and srcdir.parent.name == ".hol":
            srcdir = srcdir.parent.parent
        thy = dat.name[:-len("Theory.dat")]
        data = dat.read_bytes()
        key = f"{srcdir.relative_to(root)}/{thy}"
        out[key] = (str(srcdir), thy, hashlib.sha256(data).hexdigest(),
                    hashlib.sha256(HASH_RE.sub(b'"H"', data)).hexdigest())
    return out


def classify_dump(key, la, lb):
    """Compare theory key's dump lines on A (la) and B (lb): "same",
    "allowed" (B only adds ALLOWED_ADDITIONS lines A lacks, each once) or
    "differing"."""
    if la == lb:
        return "same"
    extra = Counter(ALLOWED_ADDITIONS.get(key, ())) - Counter(la)
    rest = []
    for l in lb:
        if extra[l]:
            extra[l] -= 1
        else:
            rest.append(l)
    return "allowed" if rest == la else "differing"


def dump_theories(clone, entries, outdir, parallel, batch=40):
    """Dump entries [(key, srcdir, thy)]; return {key: [lines]}."""
    outdir.mkdir(parents=True, exist_ok=True)
    batches = [entries[i:i + batch] for i in range(0, len(entries), batch)]

    def one(i, chunk):
        out = outdir / f"batch{i}.out"
        script = outdir / f"batch{i}.sml"
        pairs = ",\n".join(f'("{d}", "{t}")' for _, d, t in chunk)
        script.write_text(
            f'val _ = DevCmpDump.run "{out}"\n[{pairs}];\n')
        rc, _ = run([str(clone / "bin" / "hol"), "run", str(DUMP_SML),
                     str(script)], clone, outdir / f"batch{i}.log",
                    timeout=3600)
        return chunk, out, rc

    result = {}
    with cf.ThreadPoolExecutor(parallel) as ex:
        for chunk, out, rc in ex.map(lambda a: one(*a), enumerate(batches)):
            lines = out.read_text(errors="replace").splitlines() \
                if out.exists() else []
            by_thy = {}
            for ln in lines:
                parts = ln.split(" ", 2)
                if len(parts) >= 2:
                    by_thy.setdefault(parts[1], []).append(normalise(ln))
            for key, _, thy in chunk:
                result[key] = by_thy.get(
                    thy, [f"FAILED {thy} no output (batch exit {rc})"])
    return result


# ---------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------

GENVAR_RE = re.compile(r"%%genvar%%\d+")
COUNTER_RE = re.compile(r"^\[\d+\]:")


def normalise(line):
    seen = {}

    def gv(m):
        return "%%genvar%%G" + str(seen.setdefault(m.group(0), len(seen)))
    return COUNTER_RE.sub("[N]:", GENVAR_RE.sub(gv, line))


def loadpath_file(clone, path):
    """Write an SML file adding the integer and real libraries to the load
    path (the corpus and the benchmark load them)."""
    dirs = [str(clone / "src" / "integer"), str(clone / "src" / "real")]
    path.write_text("val _ = loadPath := !loadPath @ [" +
                    ", ".join(f'"{d}"' for d in dirs) + "];\n")
    return path


def run_corpus(clone, outfile, logs, tag):
    lp = loadpath_file(clone, logs / f"corpus-loadpath-{tag}.sml")
    rc, wall = run([str(clone / "bin" / "hol"), "run", str(lp),
                    str(DUMP_SML), str(CORPUS_INPUTS_SML), str(CORPUS_SML)],
                   clone, outfile,
                   timeout=3600)
    lines = [normalise(l) for l in
             outfile.read_text(errors="replace").splitlines()]
    return rc, lines


def keyed(lines):
    """Group corpus output into {case label: [lines]} (free text attaches
    to the following CASE, as it is printed while that case runs)."""
    out, pending = {}, []
    for ln in lines:
        if ln.startswith("CASE "):
            label = ln.split(" => ", 1)[0][5:]
            out[label] = pending + [ln]
            pending = []
        else:
            pending.append(ln)
    out["<trailer>"] = pending
    return out


# ---------------------------------------------------------------------------
# Simplifier timing
# ---------------------------------------------------------------------------

@dataclass
class BenchRun:
    """One benchmark process's results: per-call CPU seconds by case ID,
    each case's input and outcome, and whether the process completed."""
    exit: int
    complete: bool
    seconds: dict[str, float] = field(default_factory=dict)
    inputs: dict[str, str] = field(default_factory=dict)
    outcomes: dict[str, str] = field(default_factory=dict)
    after: dict[str, str] = field(default_factory=dict)
    last_begun: str | None = None
    errors: list[str] = field(default_factory=list)


def parse_bench(text: str, exit: int) -> BenchRun:
    """Read bench.sml's output.  The run is complete only if the process
    exited 0, printed DONE with the number of cases it timed, every timed
    case has its IN and OUT, and no line was malformed or reported a timed
    call taking another path than the untimed one (PATH), and the outcome
    of an untimed call after the timed ones (AFTER) is the first one's."""
    r = BenchRun(exit=exit, complete=False)
    done = None
    for line in text.splitlines():
        tag, _, rest = line.partition(" ")
        try:
            if tag == "BEGIN":
                r.last_begun = rest
            elif tag == "IN":
                cid, _, val = rest.partition(" ")
                r.inputs[cid] = normalise(val)
            elif tag == "OUT":
                cid, _, val = rest.partition(" ")
                r.outcomes[cid] = normalise(val)
            elif tag == "AFTER":
                cid, _, val = rest.partition(" ")
                r.after[cid] = normalise(val)
            elif tag == "TIME":
                cid, n, cpu = rest.split(" ")
                n, cpu = int(n), float(cpu)
                if not (n > 0 and math.isfinite(cpu) and cpu > 0):
                    raise ValueError(line)
                r.seconds[cid] = cpu / n
            elif tag == "PATH":
                r.errors.append(f"timed calls of {rest} took another path "
                                "than the untimed call")
            elif tag == "DONE":
                done = int(rest)
        except ValueError:
            r.errors.append(f"malformed line: {line[:80]!r}")
    unpaired = [c for c in r.seconds if c not in r.inputs
                or c not in r.outcomes or c not in r.after]
    if unpaired:
        r.errors.append(f"{len(unpaired)} timed cases without IN, OUT or "
                        f"AFTER, e.g. {unpaired[0]}")
    changed = [c for c in r.after if r.after[c] != r.outcomes.get(c)]
    if changed:
        r.errors.append(f"{len(changed)} cases whose outcome after the "
                        f"timed calls differs, e.g. {changed[0]}")
    r.complete = (exit == 0 and not r.errors
                  and done == len(r.seconds) > 0)
    return r


def workload(cid: str) -> str:
    """A case ID is <workload>/<input>."""
    return cid.rsplit("/", 1)[0]


def outcome_kind(outcome: str) -> str:
    if outcome.startswith("EXN"):
        return "exception"
    if outcome.startswith("GOALS 0 "):
        return "proved"
    if outcome.startswith("GOALS "):
        return "open"
    return "theorem"


def run_problems(runs: list[tuple[str, int, BenchRun]],
                 expected: list[str]) -> list[str]:
    """Why a set of benchmark runs [(side, pair, run)] cannot be compared:
    a run that failed or stopped early, or one lacking or adding cases."""
    want = set(expected)
    problems = []
    for side, i, r in runs:
        name = f"{side} pair {i}"
        if not r.complete:
            problems.append(f"{name}: incomplete (exit {r.exit}, last case "
                            f"begun {r.last_begun})")
        problems.extend(f"{name}: {e}" for e in r.errors)
        missing = want - set(r.seconds)
        extra = set(r.seconds) - want
        if missing:
            problems.append(f"{name}: {len(missing)} cases without a time, "
                            f"e.g. {sorted(missing)[0]}")
        if extra:
            problems.append(f"{name}: {len(extra)} unexpected cases, "
                            f"e.g. {sorted(extra)[0]}")
        bad = [c for c, t in r.seconds.items() if not t > 0]
        if bad:
            problems.append(f"{name}: non-positive time for {bad[0]}")
    return problems


def parity(runs: list[tuple[str, int, BenchRun]]) -> dict:
    """Compare inputs and outcomes: a case whose outcome varies between A's
    own runs is nondeterministic; otherwise every B run must give A's
    outcome."""
    ref = next(r for side, _, r in runs if side == "A")
    ids = sorted(ref.seconds)
    nondet, differing, inputs = [], [], []
    for c in ids:
        if any(r.inputs.get(c) != ref.inputs.get(c) for _, _, r in runs):
            inputs.append(c)
        elif any(r.outcomes.get(c) != ref.outcomes.get(c)
                 for side, _, r in runs if side == "A"):
            nondet.append(c)
        elif any(r.outcomes.get(c) != ref.outcomes.get(c)
                 for side, _, r in runs if side == "B"):
            differing.append(c)
    return {"input_differs": inputs, "outcome_differs": differing,
            "nondeterministic": nondet}


def ratio_stats(a: list[float], b: list[float], threshold: float) -> dict:
    ratios = [y / x for x, y in zip(a, b)]
    med = statistics.median(ratios)
    return {"A": a, "B": b, "ratios": ratios, "median_ratio": med,
            "flagged": med > 1 + threshold and min(ratios) > 1}


def compare_timings(pairs: list[tuple[dict[str, float], dict[str, float]]],
                    case_threshold: float,
                    workload_threshold: float) -> dict:
    """Per-pair B/A ratios for every case, every workload and the whole
    suite ("*"), from [(A seconds by case, B seconds by case)]."""
    ids = sorted(pairs[0][0])
    cases = {c: ratio_stats([a[c] for a, _ in pairs],
                            [b[c] for _, b in pairs], case_threshold)
             for c in ids}
    groups: dict[str, list[str]] = {}
    for c in ids:
        groups.setdefault(workload(c), []).append(c)
    groups["*"] = ids
    workloads = {w: ratio_stats([sum(a[c] for c in cs) for a, _ in pairs],
                                [sum(b[c] for c in cs) for _, b in pairs],
                                workload_threshold)
                 for w, cs in groups.items()}
    return {"cases": cases, "workloads": workloads,
            "members": {w: cs for w, cs in groups.items()}}


def to_confirm(screen: dict) -> list[str]:
    """Flagged cases and every case of a flagged workload."""
    ids = {c for c, r in screen["cases"].items() if r["flagged"]}
    for w, r in screen["workloads"].items():
        if r["flagged"]:
            ids.update(screen["members"][w])
    return sorted(ids)


def verdicts(screen: dict, confirm: dict | None,
             case_threshold: float, workload_threshold: float) -> dict:
    """What each flagged case and workload became on confirmation:
    regressed (flagged again), noisy (median above the threshold but some
    pair not slower) or cleared."""
    out = {"cases": {}, "workloads": {}}
    for kind, threshold in (("cases", case_threshold),
                            ("workloads", workload_threshold)):
        for k, r in screen[kind].items():
            if not r["flagged"]:
                continue
            c = confirm[kind].get(k) if confirm else None
            if c is None:
                out[kind][k] = "unconfirmed"
            elif c["flagged"]:
                out[kind][k] = "regressed"
            elif c["median_ratio"] > 1 + threshold:
                out[kind][k] = "noisy"
            else:
                out[kind][k] = "cleared"
    return out


def run_bench(clone: Path, side: str, outfile: Path, only: Path | None,
              args) -> BenchRun:
    lp = loadpath_file(clone, outfile.with_suffix(".loadpath.sml"))
    env = dict(os.environ, DEVCMP_BENCH_TARGET_MS=str(args.target_ms))
    env.pop("DEVCMP_BENCH_ONLY", None)
    if only:
        env["DEVCMP_BENCH_ONLY"] = str(only)
    with open(outfile, "w") as out:
        try:
            p = subprocess.run(
                [str(clone / "bin" / "hol"), "--gcthreads", "1", "run",
                 str(lp), str(DUMP_SML), str(CORPUS_INPUTS_SML),
                 str(BENCH_SML)],
                cwd=clone, stdout=out, stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL, env=env,
                timeout=args.bench_timeout)
            rc = p.returncode
        except subprocess.TimeoutExpired:
            rc = -1
    return parse_bench(outfile.read_text(errors="replace"), rc)


def bench_pairs(clones: dict[str, Path], npairs: int, outdir: Path,
                only: list[str] | None, args) -> list[tuple[str, int, BenchRun]]:
    """Run npairs pairs of fresh A and B benchmark processes, the two of a
    pair started together, up to --jobs processes (--jobs // 2 pairs, at
    least one) at once."""
    outdir.mkdir(parents=True, exist_ok=True)
    only_file = None
    if only is not None:
        only_file = outdir / "cases.txt"
        only_file.write_text("".join(c + "\n" for c in only))
    def pair(i: int) -> list[tuple[str, int, BenchRun]]:
        # Both processes start together; the first submitted alternates.
        order = ("A", "B") if i % 2 else ("B", "A")
        with cf.ThreadPoolExecutor(2) as two:
            futs = [(s, two.submit(run_bench, clones[s], s,
                                   outdir / f"{s}{i}.out", only_file, args))
                    for s in order]
            return [(s, i, f.result()) for s, f in futs]

    with cf.ThreadPoolExecutor(max(1, args.jobs // 2)) as ex:
        done = list(ex.map(pair, range(1, npairs + 1)))
    return sorted(x for p in done for x in p)


def timing_samples(runs, exclude=frozenset()
                   ) -> list[tuple[dict[str, float], dict[str, float]]]:
    """[(A seconds, B seconds)] per pair, without the cases in exclude."""
    by = {(s, i): {c: t for c, t in r.seconds.items() if c not in exclude}
          for s, i, r in runs}
    n = max(i for _, i, _ in runs)
    return [(by[("A", i)], by[("B", i)]) for i in range(1, n + 1)]


def path_changes(runs, reference: BenchRun) -> list[str]:
    """Cases of confirmation runs whose input or outcome is not the one the
    screening runs had."""
    return sorted({c for _, _, r in runs for c in r.seconds
                   if r.inputs.get(c) != reference.inputs.get(c)
                   or r.outcomes.get(c) != reference.outcomes.get(c)})


def measure_simplifier(clones: dict[str, Path], report: Path, args) -> dict:
    """Screen every case in --pairs pairs, then confirm what was flagged in
    --confirm-pairs fresh pairs."""
    log(f"timing: {args.pairs} pairs of benchmark processes")
    runs = bench_pairs(clones, args.pairs, report / "bench" / "screen",
                       None, args)
    expected = sorted(next(r for s, _, r in runs if s == "A").seconds)
    problems = run_problems(runs, expected)
    result = {"cases": len(expected), "problems": problems,
              "parity": parity(runs) if not problems else None,
              "kinds": {c: outcome_kind(o) for c, o in
                        next(r for s, _, r in runs if s == "A")
                        .outcomes.items()}}
    # A proof/ case is meant to replay a real proof; one that no longer
    # closes on A times something else and is reported.
    result["unproved_replays"] = sorted(
        c for c, k in result["kinds"].items()
        if workload(c) == "proof" and k != "proved")
    if result["unproved_replays"]:
        log(f"  proof replays not proved on A: {result['unproved_replays']}")
    if problems:
        log(f"  timing incomplete: {problems[0]}")
        return result
    # A case whose input or outcome differs between runs times different
    # computations: it is reported by parity and kept out of the timing.
    excluded = frozenset(c for v in result["parity"].values() for c in v)
    result["excluded"] = sorted(excluded)
    if excluded >= set(expected):
        problems.append(f"no case left to time: all {len(expected)} cases "
                        "differ between runs")
        log(f"  timing incomplete: {problems[-1]}")
        return result
    screen = compare_timings(timing_samples(runs, excluded),
                             args.case_threshold, args.workload_threshold)
    result["screen"] = screen
    confirm_ids = to_confirm(screen)
    confirm = None
    if confirm_ids:
        log(f"timing: confirming {len(confirm_ids)} flagged cases in "
            f"{args.confirm_pairs} pairs")
        cruns = bench_pairs(clones, args.confirm_pairs,
                            report / "bench" / "confirm", confirm_ids, args)
        cproblems = run_problems(cruns, confirm_ids)
        if not cproblems:
            reference = next(r for s, _, r in runs if s == "A")
            changed = path_changes(cruns, reference)
            if changed:
                cproblems = [f"{len(changed)} cases with another input or "
                             f"outcome than in screening, e.g. {changed[0]}"]
        if cproblems:
            problems.extend(f"confirmation: {p}" for p in cproblems)
        else:
            confirm = compare_timings(timing_samples(cruns),
                                      args.case_threshold,
                                      args.workload_threshold)
            # A workload is judged on confirmation only if all its cases
            # were rerun, i.e. it was flagged itself.
            confirm["workloads"] = {
                w: r for w, r in confirm["workloads"].items()
                if w in screen["workloads"]
                and screen["workloads"][w]["flagged"]}
    result["confirm"] = confirm
    result["verdicts"] = verdicts(screen, confirm, args.case_threshold,
                                  args.workload_threshold)
    v = result["verdicts"]
    log(f"  flagged: {len(v['cases'])} cases, {len(v['workloads'])} "
        f"workloads; regressed: "
        f"{sum(x == 'regressed' for d in v.values() for x in d.values())}")
    return result


def timing_outcome(t: dict) -> tuple[bool, bool]:
    """(regressed, inconclusive) from measure_simplifier's result."""
    if t["problems"]:
        return False, True
    vs = [x for d in t["verdicts"].values() for x in d.values()]
    return ("regressed" in vs,
            any(x in ("noisy", "unconfirmed") for x in vs))


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--report", type=Path, required=True)
    ap.add_argument("--repo", type=Path, default=Path.cwd())
    ap.add_argument("--base")
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--work", type=Path)
    ap.add_argument("--seq", type=Path,
                    help="build sequence (default: full src/ sequence)")
    ap.add_argument("--jobs", type=int, default=max(1, os.cpu_count() // 2),
                    help="build jobs per side; also the most benchmark "
                    "processes at once")
    ap.add_argument("--pairs", type=int, default=5,
                    help="A/B benchmark process pairs for screening")
    ap.add_argument("--confirm-pairs", type=int, default=10,
                    help="fresh pairs that rerun flagged cases")
    ap.add_argument("--case-threshold", type=float, default=0.10)
    ap.add_argument("--workload-threshold", type=float, default=0.03)
    ap.add_argument("--target-ms", type=float, default=25,
                    help="CPU milliseconds per timed batch of calls")
    ap.add_argument("--bench-timeout", type=float, default=3600,
                    help="seconds a benchmark process may run")
    ap.add_argument("--keep", action="store_true",
                    help="keep the built clones")
    args = ap.parse_args()
    if args.pairs < 3 or args.confirm_pairs < 3:
        ap.error(f"--pairs and --confirm-pairs need at least 3 each, got "
                 f"{args.pairs} and {args.confirm_pairs}")

    repo = Path(git(args.repo, "rev-parse", "--show-toplevel"))
    args.main_repo = Path(git(repo, "rev-parse", "--path-format=absolute",
                              "--git-common-dir")).parent
    base = args.base or git(repo, "merge-base", "HEAD", "origin/develop")
    sha = {"A": git(repo, "rev-parse", "--verify", base + "^{commit}"),
           "B": git(repo, "rev-parse", "--verify", args.head + "^{commit}")}
    args.work = (args.work or repo / ".agent-files" / "devcompare-work")
    args.work = args.work.resolve()
    report = args.report.resolve()
    logs = report / "logs"
    for d in (args.work, report, logs):
        d.mkdir(parents=True, exist_ok=True)
    if args.seq:
        seqfile = args.seq.resolve()
    else:
        seqfile = report / "build-sequence"
        seqfile.write_text(SRC_SEQUENCE)
    log(f"A = {sha['A']}  B = {sha['B']}  -j{args.jobs} per side")

    summary = {"A": sha["A"], "B": sha["B"], "jobs": args.jobs,
               "sequence": seqfile.read_text(),
               "timing_settings": {
                   "pairs": args.pairs, "confirm_pairs": args.confirm_pairs,
                   "case_threshold": args.case_threshold,
                   "workload_threshold": args.workload_threshold,
                   "target_ms": args.target_ms}}
    try:
        log("building A and B")
        with cf.ThreadPoolExecutor(2) as ex:
            builds = list(ex.map(lambda s: build_side(args, s, sha[s],
                                                      seqfile, logs), "AB"))
        for b in builds:
            log(f"  {b['side']} built: exit {b['exit']}, {b['wall']:.0f}s wall")
        clones = {b["side"]: Path(b["dir"]) for b in builds}
        behaviour = compare_behaviour(clones, report, logs, args)
        timing = measure_simplifier(clones, report, args)
    except HarnessError as e:
        log(f"HARNESS FAILURE: {e}")
        summary["harness_error"] = str(e)
        (report / "summary.json").write_text(json.dumps(summary, indent=1))
        return 4
    if not args.keep:
        for c in clones.values():
            shutil.rmtree(c)

    summary["builds"] = builds
    summary["behaviour"] = behaviour
    build_fail = [f"{b['side']} exit {b['exit']}" for b in builds
                  if b["exit"] != 0]
    par = timing["parity"] or {}
    behaviour_diff = bool(build_fail or behaviour["theories"]["only_A"] or
                          behaviour["theories"]["differing"] or
                          behaviour["theories"]["dump_failures"] or
                          behaviour["corpus"]["differing_cases"] or
                          behaviour["corpus"]["incomplete"] or
                          par.get("input_differs") or
                          par.get("outcome_differs"))
    regressed, inconclusive = timing_outcome(timing)
    summary["build_failures"] = build_fail
    summary["timing"] = {k: timing[k] for k in
                         ("cases", "problems", "parity", "verdicts")
                         if k in timing}
    summary["verdict"] = {"behaviour_difference": behaviour_diff,
                          "simplifier_regression": regressed,
                          "timing_inconclusive": inconclusive}
    (report / "summary.json").write_text(json.dumps(summary, indent=1))
    write_timing_data(report, timing)
    write_report(report, summary, timing)
    log(f"report: {report / 'REPORT.md'}")
    return ((1 if behaviour_diff else 0) | (2 if regressed else 0) |
            (4 if inconclusive else 0))


def compare_behaviour(clones, report, logs, args):
    log("comparing theories")
    tf = {s: theory_files(clones[s]) for s in "AB"}
    only_a = sorted(set(tf["A"]) - set(tf["B"]))
    only_b = sorted(set(tf["B"]) - set(tf["A"]))
    common = sorted(set(tf["A"]) & set(tf["B"]))
    identical = [k for k in common if tf["A"][k][2] == tf["B"][k][2]]
    modulo_parents = [k for k in common if tf["A"][k][2] != tf["B"][k][2]
                      and tf["A"][k][3] == tf["B"][k][3]]
    to_dump = [k for k in common if tf["A"][k][3] != tf["B"][k][3]]
    log(f"  {len(common)} common theories: {len(identical)} identical, "
        f"{len(modulo_parents)} identical modulo parent hashes, "
        f"{len(to_dump)} to dump; only A {len(only_a)}, only B {len(only_b)}")
    dumps = {}
    for s in "AB":
        entries = [(k, tf[s][k][0], tf[s][k][1]) for k in to_dump]
        dumps[s] = dump_theories(clones[s], entries, logs / f"dump-{s}",
                                 max(1, args.jobs))
    differing, allowed, dat_only, failures = [], [], [], []
    ddir = report / "theory-diffs"
    for k in to_dump:
        la, lb = dumps["A"][k], dumps["B"][k]
        if any(l.startswith("FAILED") for l in la + lb):
            failures.append(k)
        kind = classify_dump(k, la, lb)
        if kind != "same":
            ddir.mkdir(exist_ok=True)
            (ddir / (k.replace("/", "__") + ".diff")).write_text(
                udiff(la, lb, f"A/{k}", f"B/{k}"))
        {"differing": differing, "allowed": allowed,
         "same": dat_only}[kind].append(k)
    log(f"  theorem-level: {len(differing)} differing, {len(allowed)} "
        f"differing only by allowed additions, {len(dat_only)} "
        f"identical (theory file differs only outside the dump), "
        f"{len(failures)} dump failures")

    log("running API corpus")
    out = {}
    rc_a1, out["A"] = run_corpus(clones["A"], report / "corpus-A.out",
                                 logs, "A")
    rc_a2, a2 = run_corpus(clones["A"], logs / "corpus-A-rerun.out",
                           logs, "A2")
    rc_b, out["B"] = run_corpus(clones["B"], report / "corpus-B.out",
                                logs, "B")
    ka, ka2, kb = keyed(out["A"]), keyed(a2), keyed(out["B"])
    nondet = sorted(k for k in set(ka) | set(ka2) if ka.get(k) != ka2.get(k))
    labels = sorted(set(ka) | set(kb))
    diff_cases = [k for k in labels if k not in nondet and
                  ka.get(k) != kb.get(k)]
    incomplete = [s for s, rc, lines in (("A", rc_a1, out["A"]),
                                         ("B", rc_b, out["B"]))
                  if rc != 0 or "DONE" not in lines]
    if diff_cases:
        (report / "corpus.diff").write_text("".join(
            udiff(ka.get(k, []), kb.get(k, []), f"A/{k}", f"B/{k}")
            for k in diff_cases))
    ncases = sum(1 for l in out["A"] if l.startswith("CASE "))
    log(f"  corpus: {ncases} cases, {len(diff_cases)} differing, "
        f"{len(nondet)} nondeterministic, incomplete: {incomplete or 'none'}")
    return {"theories": {"common": len(common), "identical": len(identical),
                         "identical_modulo_parent_hashes":
                             len(modulo_parents),
                         "dumped": len(to_dump), "differing": differing,
                         "allowed_additions_only": allowed,
                         "dat_only_differences": dat_only,
                         "dump_failures": failures,
                         "only_A": only_a, "only_B": only_b},
            "corpus": {"cases": ncases, "differing_cases": diff_cases,
                       "nondeterministic": nondet,
                       "incomplete": incomplete}}


def udiff(a, b, na, nb):
    import difflib
    return "".join(l + "\n" for l in
                   difflib.unified_diff(a, b, na, nb, lineterm="", n=1))


def write_timing_data(report: Path, t: dict) -> None:
    """timing.json: every sample, screening and confirmation;
    timing-cases.csv: one line per case, for charts."""
    (report / "timing.json").write_text(json.dumps(
        {k: t.get(k) for k in ("screen", "confirm", "verdicts", "kinds")},
        indent=0))
    if "screen" not in t:
        return
    lines = ["id,workload,kind,median_A_us,median_B_us,median_ratio,"
             "min_ratio,max_ratio,verdict"]
    for c, r in t["screen"]["cases"].items():
        lines.append(",".join([
            c, workload(c), t["kinds"].get(c, ""),
            f"{statistics.median(r['A']) * 1e6:.1f}",
            f"{statistics.median(r['B']) * 1e6:.1f}",
            f"{r['median_ratio']:.4f}", f"{min(r['ratios']):.4f}",
            f"{max(r['ratios']):.4f}", t["verdicts"]["cases"].get(c, "")]))
    (report / "timing-cases.csv").write_text("\n".join(lines) + "\n")


def fmt_ratios(r: dict) -> str:
    return " ".join(f"{x:.3f}" for x in r["ratios"])


def timing_section(t: dict, s: dict) -> list[str]:
    st = s["timing_settings"]
    L = ["## Simplifier timing", "",
         f"CPU per call in bench.sml's {t['cases']} cases, {st['pairs']} "
         f"pairs of A/B processes; flagged cases rerun in "
         f"{st['confirm_pairs']} fresh pairs.  A case is flagged at median "
         f"B/A > {1 + st['case_threshold']:.2f} with every pair > 1, a "
         f"workload or the suite (`*`) at > "
         f"{1 + st['workload_threshold']:.2f}.", ""]
    if t["problems"]:
        L += ["**Timing incomplete** (exit bit 4):", ""]
        L += [f"- {p}" for p in t["problems"]]
        L.append("")
    par = t["parity"]
    if par:
        L += [f"- outcome differs A vs B: **{len(par['outcome_differs'])}**; "
              f"input differs: **{len(par['input_differs'])}**; "
              f"nondeterministic (A vs A): {len(par['nondeterministic'])}; all "
              f"these are left out of the timing"]
        L += [f"  - `{c}`" for c in par["outcome_differs"][:50] +
              par["input_differs"][:50]]
        L.append("")
    if t.get("unproved_replays"):
        L += ["Proof replays that do not close on A (timed, but not the "
              "original proof):", ""]
        L += [f"- `{c}`" for c in t["unproved_replays"]]
        L.append("")
    if "screen" not in t:
        return L
    v = t["verdicts"]
    for kind in ("workloads", "cases"):
        L.append(f"Flagged {kind}: {len(v[kind])}" +
                 ("" if v[kind] else " (none)"))
        for k, verdict in sorted(v[kind].items()):
            sr = t["screen"][kind][k]
            cr = (t["confirm"] or {}).get(kind, {}).get(k)
            L.append(f"- `{k}` **{verdict}**: screening x"
                     f"{sr['median_ratio']:.3f} ({fmt_ratios(sr)})" +
                     (f"; confirmation x{cr['median_ratio']:.3f} "
                      f"({fmt_ratios(cr)})" if cr else ""))
        L.append("")
    counts: dict[str, Counter] = {}
    for c, k in t["kinds"].items():
        if c in t["screen"]["cases"]:     # not left out by parity
            counts.setdefault(workload(c), Counter())[k] += 1
    L += ["Workloads (CPU of one call of each of the workload's cases, summed; "
          "outcomes of its calls):", "",
          "| workload | cases | outcomes | A ms | B ms | B/A median | "
          "B/A per pair |", "|---|---|---|---|---|---|---|"]
    for w, r in sorted(t["screen"]["workloads"].items()):
        n = len(t["screen"]["members"][w])
        kinds = ", ".join(f"{k} {c}" for k, c in sorted(
            (counts.get(w) or sum(counts.values(), Counter())).items()))
        L.append(f"| `{w}` | {n} | {kinds} | "
                 f"{statistics.median(r['A']) * 1e3:.1f} | "
                 f"{statistics.median(r['B']) * 1e3:.1f} | "
                 f"{r['median_ratio']:.3f} | {fmt_ratios(r)} |")
    cases = t["screen"]["cases"]
    for title, key in (("Largest B/A", lambda c: -cases[c]["median_ratio"]),
                       ("Smallest B/A", lambda c: cases[c]["median_ratio"])):
        L += ["", f"{title} cases (screening):", ""]
        L += [f"- `{c}` x{cases[c]['median_ratio']:.3f} "
              f"({statistics.median(cases[c]['A']) * 1e6:.0f} -> "
              f"{statistics.median(cases[c]['B']) * 1e6:.0f} us; "
              f"{fmt_ratios(cases[c])})"
              for c in sorted(cases, key=key)[:15]]
    L += ["", "Raw samples: timing.json; per case: timing-cases.csv; "
          "process output: bench/."]
    return L


def write_report(report, s, timing):
    th, co = s["behaviour"]["theories"], s["behaviour"]["corpus"]
    v = s["verdict"]
    L = [f"# develop comparison: {s['B'][:10]} vs {s['A'][:10]}", "",
         f"- A (base) `{s['A']}`", f"- B (head) `{s['B']}`",
         f"- A and B built concurrently at -j{s['jobs']} each", "",
         "## Verdict", "",
         f"- behaviour difference: **{'YES' if v['behaviour_difference'] else 'no'}**",
         f"- simplifier regression: **{'YES' if v['simplifier_regression'] else 'no'}**",
         f"- timing incomplete or inconclusive: **{'YES' if v['timing_inconclusive'] else 'no'}**",
         "", "## Builds", ""]
    L += [f"- {b['side']}: exit {b['exit']}, {b['wall']:.0f}s wall"
          for b in s["builds"]]
    L += ["", "## Theories", "",
          f"- common: {th['common']}; byte-identical: {th['identical']}; "
          f"identical modulo parent hashes: "
          f"{th['identical_modulo_parent_hashes']}",
          f"- dumped and compared theorem by theorem: {th['dumped']}",
          f"- **differing at theorem level: {len(th['differing'])}**"]
    L += [f"  - `{k}` (theory-diffs/{k.replace('/', '__')}.diff)"
          for k in th["differing"]]
    L += [f"- differing only by allowed additions (ALLOWED_ADDITIONS): "
          f"{len(th['allowed_additions_only'])}"]
    L += [f"  - `{k}` (theory-diffs/{k.replace('/', '__')}.diff)"
          for k in th["allowed_additions_only"]]
    L += [f"- theory file differs but dump identical: "
          f"{len(th['dat_only_differences'])}"]
    L += [f"  - `{k}`" for k in th["dat_only_differences"]]
    L += [f"- dump failures: {len(th['dump_failures'])}"]
    L += [f"  - `{k}`" for k in th["dump_failures"]]
    L += [f"- **only in A (missing from B): {len(th['only_A'])}**"]
    L += [f"  - `{k}`" for k in th["only_A"]]
    L += [f"- only in B (new): {len(th['only_B'])}"]
    L += [f"  - `{k}`" for k in th["only_B"]]
    L += ["", "## API corpus", "",
          f"- cases: {co['cases']}; **differing: "
          f"{len(co['differing_cases'])}** (corpus.diff); nondeterministic "
          f"(A vs A, excluded): {len(co['nondeterministic'])}; incomplete "
          f"runs: {co['incomplete'] or 'none'}"]
    L += [f"  - `{k}`" for k in co["differing_cases"][:50]]
    L += [f"  - nondeterministic: `{k}`" for k in co["nondeterministic"]]
    L += [""] + timing_section(timing, s)
    if s["build_failures"]:
        L += ["", "## Build failures", ""] + \
             [f"- {x}" for x in s["build_failures"]]
    (report / "REPORT.md").write_text("\n".join(L) + "\n")


if __name__ == "__main__":
    sys.exit(main())
