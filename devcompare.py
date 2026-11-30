#!/usr/bin/env python3
"""Compare a HOL4 branch against develop: behaviour and build performance.

A development/validation aid; deliberately NOT part of the repository.

    devcompare.py --report DIR [--base REV] [--head REV] [--rounds N] ...

A (--base) defaults to `git merge-base HEAD origin/develop`, B (--head) to
HEAD, both resolved in --repo.  For every round, A and B are cloned fresh
(`git clone --shared` from the main worktree), configured and built
concurrently with the same build sequence (default: the full src/
sequence, no selftests, no examples), each with half the cores.

Round 1 is also compared for behaviour:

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
    nondeterministic and excluded.

Performance: Holmake records each target's child CPU seconds in
.hol/build-logs/target-times.  Per target, B regresses when its median is
more than --threshold above A's, by at least --min-seconds, and every B
sample exceeds every A sample.  The whole build regresses when the median
of the per-round B/A CPU-total ratios exceeds --total-threshold and every
round's ratio exceeds 1.

Exit status: 0 clean; bit 1 behaviour difference; bit 2 performance
regression; 4 harness failure.  The report (REPORT.md, summary.json and
raw evidence) goes to --report.
"""

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
DUMP_SML = HERE / "dump.sml"
CORPUS_SML = HERE / "corpus.sml"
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

def build_side(args, side, sha, rnd, seqfile, logs):
    dest = args.work / f"r{rnd}-{side}"
    if dest.exists():
        shutil.rmtree(dest)
    git(args.work, "clone", "-q", "--shared", "--no-checkout",
        str(args.main_repo), str(dest))
    git(dest, "checkout", "-q", "--detach", sha)
    with open(dest / "tools" / "smart-configure.sml") as conf:
        rc, _ = run(["poly"], dest, logs / f"r{rnd}-{side}-configure.log",
                    stdin=conf)
    if rc != 0:
        raise HarnessError(f"{side}: configure failed (round {rnd})")
    cmd = ["bin/build", f"--seq={seqfile}", "-j", str(args.jobs), "-k"]
    rc, wall = run(cmd, dest, logs / f"r{rnd}-{side}-build.log")
    times = dest / ".hol" / "build-logs" / "target-times"
    return {"side": side, "round": rnd, "dir": str(dest), "exit": rc,
            "wall": wall,
            "times": read_times(times) if times.exists() else {}}


def read_times(path):
    out = {}
    for line in path.read_text().splitlines():
        if line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) == 2:
            try:
                out[parts[0]] = float(parts[1])
            except ValueError:
                pass
    return out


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


def run_corpus(clone, outfile, logs, tag):
    lp = logs / f"corpus-loadpath-{tag}.sml"
    dirs = [str(clone / "src" / "integer"), str(clone / "src" / "real")]
    lp.write_text("val _ = loadPath := !loadPath @ [" +
                  ", ".join(f'"{d}"' for d in dirs) + "];\n")
    rc, wall = run([str(clone / "bin" / "hol"), "run", str(lp),
                    str(DUMP_SML), str(CORPUS_SML)], clone, outfile,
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
# Timing
# ---------------------------------------------------------------------------

def analyse_times(builds, rounds, args):
    a = [b["times"] for b in sorted(builds["A"], key=lambda b: b["round"])]
    b = [b["times"] for b in sorted(builds["B"], key=lambda b: b["round"])]
    common = set.intersection(*(set(t) for t in a + b))
    per_target, regress = [], []
    for k in sorted(common):
        sa = [t[k] for t in a]
        sb = [t[k] for t in b]
        ma, mb = statistics.median(sa), statistics.median(sb)
        ratio = mb / ma if ma > 0 else (1.0 if mb == 0 else float("inf"))
        row = {"target": k, "A": sa, "B": sb, "medA": ma, "medB": mb,
               "ratio": ratio}
        per_target.append(row)
        if (ratio > 1 + args.threshold and mb - ma >= args.min_seconds
                and min(sb) > max(sa)):
            regress.append(row)
    tot_a = [sum(t[k] for k in common) for t in a]
    tot_b = [sum(t[k] for k in common) for t in b]
    paired = [y / x for x, y in zip(tot_a, tot_b)]
    total = {"A": tot_a, "B": tot_b, "paired_ratios": paired,
             "median_ratio": statistics.median(paired),
             "regressed": (statistics.median(paired) > 1 + args.total_threshold
                           and all(r > 1 for r in paired))}
    only = {"A": sorted(set.union(*map(set, a)) - set.union(*map(set, b))),
            "B": sorted(set.union(*map(set, b)) - set.union(*map(set, a)))}
    return {"common_targets": len(common), "total": total,
            "regressions": regress, "per_target": per_target, "only": only}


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
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--jobs", type=int, default=max(1, os.cpu_count() // 2))
    ap.add_argument("--threshold", type=float, default=0.03)
    ap.add_argument("--total-threshold", type=float, default=0.01)
    ap.add_argument("--min-seconds", type=float, default=1.0)
    ap.add_argument("--keep", action="store_true",
                    help="keep the last round's clones")
    args = ap.parse_args()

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
    log(f"A = {sha['A']}  B = {sha['B']}  rounds = {args.rounds}  "
        f"-j{args.jobs} per side")

    summary = {"A": sha["A"], "B": sha["B"], "rounds": args.rounds,
               "jobs": args.jobs, "sequence": seqfile.read_text(),
               "thresholds": {"target": args.threshold,
                              "total": args.total_threshold,
                              "min_seconds": args.min_seconds}}
    builds = {"A": [], "B": []}
    behaviour = {}
    try:
        for rnd in range(1, args.rounds + 1):
            order = ["A", "B"] if rnd % 2 else ["B", "A"]
            log(f"round {rnd}: building {' and '.join(order)}")
            with cf.ThreadPoolExecutor(2) as ex:
                futs = [ex.submit(build_side, args, s, sha[s], rnd, seqfile,
                                  logs) for s in order]
                for f in futs:
                    res = f.result()
                    builds[res["side"]].append(res)
                    log(f"  {res['side']} built: exit {res['exit']}, "
                        f"{res['wall']:.0f}s wall, "
                        f"{len(res['times'])} timed targets")
            clones = {s: Path(builds[s][-1]["dir"]) for s in "AB"}
            if rnd == 1:
                behaviour = compare_behaviour(clones, report, logs, args)
            if rnd < args.rounds or not args.keep:
                for c in clones.values():
                    shutil.rmtree(c)
    except HarnessError as e:
        log(f"HARNESS FAILURE: {e}")
        summary["harness_error"] = str(e)
        (report / "summary.json").write_text(json.dumps(summary, indent=1))
        return 4

    for s in "AB":
        summary[f"builds_{s}"] = [{k: v for k, v in b.items()
                                   if k != "times"} for b in builds[s]]
        for b in builds[s]:
            (report / "times").mkdir(exist_ok=True)
            (report / "times" / f"r{b['round']}-{s}.txt").write_text(
                "".join(f"{k} {v}\n" for k, v in sorted(b["times"].items())))
    timing = analyse_times(builds, args.rounds, args)
    summary["behaviour"] = behaviour
    summary["timing"] = {k: v for k, v in timing.items() if k != "per_target"}
    (report / "timing-per-target.json").write_text(
        json.dumps(timing["per_target"], indent=0))

    build_fail = [f"{s} round {b['round']} exit {b['exit']}"
                  for s in "AB" for b in builds[s] if b["exit"] != 0]
    behaviour_diff = bool(build_fail or behaviour["theories"]["only_A"] or
                          behaviour["theories"]["differing"] or
                          behaviour["theories"]["dump_failures"] or
                          behaviour["corpus"]["differing_cases"] or
                          behaviour["corpus"]["incomplete"])
    perf_regress = bool(timing["regressions"] or
                        timing["total"]["regressed"])
    summary["build_failures"] = build_fail
    summary["verdict"] = {"behaviour_difference": behaviour_diff,
                          "performance_regression": perf_regress}
    (report / "summary.json").write_text(json.dumps(summary, indent=1))
    write_report(report, summary, timing, args)
    log(f"report: {report / 'REPORT.md'}")
    return (1 if behaviour_diff else 0) | (2 if perf_regress else 0)


def compare_behaviour(clones, report, logs, args):
    log("round 1: comparing theories")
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

    log("round 1: running API corpus")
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


def write_report(report, s, timing, args):
    bh, th, co = s["behaviour"], s["behaviour"]["theories"], \
        s["behaviour"]["corpus"]
    tot = timing["total"]
    v = s["verdict"]
    L = [f"# develop comparison: {s['B'][:10]} vs {s['A'][:10]}", "",
         f"- A (base) `{s['A']}`", f"- B (head) `{s['B']}`",
         f"- {s['rounds']} rounds, A and B built concurrently at "
         f"-j{s['jobs']} each", "",
         "## Verdict", "",
         f"- behaviour difference: **{'YES' if v['behaviour_difference'] else 'no'}**",
         f"- performance regression: **{'YES' if v['performance_regression'] else 'no'}**",
         "", "## Builds", ""]
    for side in "AB":
        for b in s[f"builds_{side}"]:
            L.append(f"- {side} round {b['round']}: exit {b['exit']}, "
                     f"{b['wall']:.0f}s wall")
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
    L += ["", "## Build performance (child CPU seconds)", "",
          f"- common targets: {timing['common_targets']}",
          "- totals per round A: " +
          ", ".join(f"{x:.0f}" for x in tot["A"]) + "; B: " +
          ", ".join(f"{x:.0f}" for x in tot["B"]),
          "- B/A per round: " +
          ", ".join(f"{r:.4f}" for r in tot["paired_ratios"]) +
          f"; median {tot['median_ratio']:.4f} "
          f"(threshold {1 + args.total_threshold:.2f}) -> "
          f"**{'REGRESSED' if tot['regressed'] else 'ok'}**",
          f"- targets regressed (> {args.threshold:.0%}, >= "
          f"{args.min_seconds}s, fully separated): "
          f"**{len(timing['regressions'])}**"]
    for r in timing["regressions"]:
        L.append(f"  - `{r['target']}` {r['medA']:.2f}s -> {r['medB']:.2f}s "
                 f"(x{r['ratio']:.3f}); A {r['A']} B {r['B']}")
    top = sorted((r for r in timing["per_target"] if r["medA"] >= 5),
                 key=lambda r: -r["ratio"])[:15]
    L += ["", "Largest B/A median ratios among targets >= 5s:", ""]
    L += [f"- `{r['target']}` {r['medA']:.2f}s -> {r['medB']:.2f}s "
          f"(x{r['ratio']:.3f})" for r in top]
    L += ["", f"Timed only in A: {len(timing['only']['A'])}; only in B: "
          f"{len(timing['only']['B'])} (timing-per-target.json, times/)"]
    if s["build_failures"]:
        L += ["", "## Build failures", ""] + \
             [f"- {x}" for x in s["build_failures"]]
    (report / "REPORT.md").write_text("\n".join(L) + "\n")


if __name__ == "__main__":
    sys.exit(main())
