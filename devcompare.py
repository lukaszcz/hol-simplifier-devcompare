#!/usr/bin/env python3
"""Compare a HOL4 branch against develop: behaviour and simplifier speed.

A development/validation aid; deliberately NOT part of the repository.

    devcompare.py --report DIR [--base REV] [--head REV] [--keep] ...

A (--base) defaults to `git merge-base HEAD origin/develop`, B (--head) to
HEAD, both resolved in --repo.  A is built --base-builds times and B
--head-builds times, each a separate clone (`git clone --shared` from the
main worktree) configured and built with the same build sequence (default:
the full src/ sequence, no selftests, no examples), two at a time with
--jobs cores each.  A run reuses a finished clone in --work of the same
commit and sequence instead of building it again; with --keep the clones
it built stay there too.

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
built HOLs, as CPU seconds per call, each case over a number of calls
calibrated once.  In each of --rounds rounds one fresh process per build
runs it, all at once.  A case, a workload (one call of each of its cases,
summed) and the whole suite are slower only when B's mean log CPU over its
builds exceeds A's by more than the measured noise allows: separate builds
of the same source differ by a shift shared by all cases, and so does each
process, so the test is against the variance of build means (shift,
per-unit build variation and process noise), with --alpha the nominal
chance that an unchanged B is reported slower, corrected for the number of
tests.  Candidates are rerun in --confirm-rounds fresh rounds with a few
anchor cases that re-measure the build shift, and only those still
significant there count.  See README.md.

Exit status, bits: 1 behaviour difference; 2 simplifier regression;
4 timing incomplete (a build or benchmark process failed, a case or
sample is missing), or harness failure.  The report (REPORT.md, summary.json and raw
evidence) goes to --report.
"""

import argparse
import concurrent.futures as cf
import dataclasses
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
        except OSError as e:
            out.write(f"\n*** devcompare: cannot run {cmd[0]}: {e}\n")
            rc = -1
    return rc, time.monotonic() - t0


# ---------------------------------------------------------------------------
# Clone, configure, build
# ---------------------------------------------------------------------------

MARKER = ".devcompare-built"


def build_marker(sha: str, seqfile: Path) -> str:
    return f"{sha}\n{hashlib.sha256(seqfile.read_bytes()).hexdigest()}\n"


def reusable(d: Path) -> bool:
    """A finished clone of its own (not a symlink, nor a directory of an
    enclosing repository), at the commit its marker names, with no
    tracked file changed and an executable bin/hol."""
    m = d / MARKER
    if d.is_symlink() or m.is_symlink() or not m.is_file():
        return False
    hol = d / "bin" / "hol"
    if not os.access(hol, os.X_OK) or not hol.is_file():
        return False
    try:
        return (Path(git(d, "rev-parse", "--show-toplevel")) == d.resolve()
                and m.read_text().startswith(git(d, "rev-parse", "HEAD")
                                             + "\n")
                and not git(d, "status", "--porcelain",
                            "--untracked-files=no"))
    except subprocess.CalledProcessError:
        return False


def plan_builds(args, sha: dict[str, str], seqfile: Path
                ) -> list[tuple[str, str, Path, bool]]:
    """(label, sha, clone, reused) for A1..A<base-builds> and
    B1..B<head-builds>.  A clone in --work whose marker says it finished
    building this sha with this sequence, still checked out at it with no
    tracked file changed, is reused, each by one label only; the rest are
    new clones."""
    pool = {}
    for d in sorted(args.work.iterdir()):
        if reusable(d):
            pool.setdefault((d / MARKER).read_text(), []).append(d)
    taken = {d.name for d in args.work.iterdir()}
    plan = []
    for side, k in (("A", args.base_builds), ("B", args.head_builds)):
        free = pool.get(build_marker(sha[side], seqfile), [])
        for i in range(1, k + 1):
            if free:
                plan.append((f"{side}{i}", sha[side], free.pop(0), True))
                continue
            n = 1
            while f"{sha[side][:12]}-{n}" in taken:
                n += 1
            taken.add(f"{sha[side][:12]}-{n}")
            plan.append((f"{side}{i}", sha[side],
                         args.work / f"{sha[side][:12]}-{n}", False))
    return plan


def build_side(args, label, sha, dest, seqfile, logs, new):
    git(args.work, "clone", "-q", "--shared", "--no-checkout",
        str(args.main_repo), str(dest))
    new.append(dest)
    git(dest, "checkout", "-q", "--detach", sha)
    with open(dest / "tools" / "smart-configure.sml") as conf:
        rc, _ = run(["poly"], dest, logs / f"{label}-configure.log",
                    stdin=conf)
    if rc != 0:
        raise HarnessError(f"{label}: configure failed")
    cmd = ["bin/build", f"--seq={seqfile}", "-j", str(args.jobs), "-k"]
    rc, wall = run(cmd, dest, logs / f"{label}-build.log")
    if rc == 0 and args.keep:
        (dest / MARKER).write_text(build_marker(sha, seqfile))
    return {"side": label, "dir": str(dest), "exit": rc, "wall": wall,
            "reused": False}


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
        out.unlink(missing_ok=True)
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
                    ", ".join('"' + d.replace("\\", "\\\\")
                              .replace('"', '\\"') + '"' for d in dirs)
                    + "];\n")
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
    """One benchmark process's results: per-call CPU seconds and calls per
    timed batch by case ID, each case's input and outcome, and whether the
    process completed."""
    exit: int
    complete: bool
    seconds: dict[str, float] = field(default_factory=dict)
    calls: dict[str, int] = field(default_factory=dict)
    inputs: dict[str, str] = field(default_factory=dict)
    outcomes: dict[str, str] = field(default_factory=dict)
    after: dict[str, str] = field(default_factory=dict)
    last_begun: str | None = None
    errors: list[str] = field(default_factory=list)


# Per-call CPU bounds (seconds) keeping logs and ratios in float range.
MIN_CALL, MAX_CALL = 1e-12, 1e6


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
            if done is not None:
                raise ValueError(line)
            if tag == "BEGIN":
                r.last_begun = rest
            elif tag == "IN":
                cid, sep, val = rest.partition(" ")
                if not (cid and sep and val.strip()) or cid in r.inputs:
                    raise ValueError(line)
                r.inputs[cid] = normalise(val)
            elif tag == "OUT":
                cid, sep, val = rest.partition(" ")
                if not (cid and sep and val.strip()) or cid in r.outcomes:
                    raise ValueError(line)
                r.outcomes[cid] = normalise(val)
            elif tag == "AFTER":
                cid, sep, val = rest.partition(" ")
                if not (cid and sep and val.strip()) or cid in r.after:
                    raise ValueError(line)
                r.after[cid] = normalise(val)
            elif tag == "TIME":
                cid, n, cpu = rest.split(" ")
                n, cpu = int(n), float(cpu)
                if not (n > 0 and math.isfinite(cpu)
                        and MIN_CALL < cpu / n < MAX_CALL
                        and cid not in r.seconds):
                    raise ValueError(line)
                r.seconds[cid] = cpu / n
                r.calls[cid] = n
            elif tag == "PATH":
                r.errors.append(f"timed calls of {rest} took another path "
                                "than the untimed call")
            elif tag == "DONE":
                done = int(rest)
        except (ValueError, OverflowError):
            r.errors.append(f"malformed line: {line[:80]!r}")
    unpaired = [c for c in r.seconds.keys() | r.inputs.keys()
                | r.outcomes.keys() | r.after.keys()
                if not all(c in d for d in (r.seconds, r.inputs, r.outcomes,
                                            r.after))]
    if unpaired:
        r.errors.append(f"{len(unpaired)} cases without all of IN, OUT, "
                        f"TIME and AFTER, e.g. {sorted(unpaired)[0]}")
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


# A run is (build label, round, BenchRun); labels are A1.., B1.., the
# first letter being the side.
Run = tuple[str, int, BenchRun]


def run_problems(runs: list[Run], expected: list[str],
                 counts: dict[str, int] | None = None) -> list[str]:
    """Why a set of benchmark runs cannot be compared: a run that failed or
    stopped early, lacks or adds cases, or did not time the calibrated
    number of calls."""
    want = set(expected)
    problems = []
    for label, i, r in runs:
        name = f"{label} round {i}"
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
        if counts is not None:
            off = sorted(c for c, n in r.calls.items() if counts.get(c) != n)
            if off:
                problems.append(f"{name}: {len(off)} cases not timed over "
                                f"the calibrated number of calls, e.g. "
                                f"{off[0]}")
    return problems


def parity(runs: list[Run]) -> dict:
    """Compare inputs and outcomes over the runs that reached each case,
    inputs first: a case whose input varies between the A builds' runs is
    nondeterministic; else a B input other than A's is input_differs;
    else a case whose outcome varies between A's runs is nondeterministic;
    else every B run must give A's outcome."""
    nondet, differing, inputs = [], [], []
    for c in sorted({c for _, _, r in runs for c in r.inputs}):
        ins = [r.inputs[c] for _, _, r in runs if c in r.inputs]
        a_ins = {r.inputs[c] for l, _, r in runs
                 if l[0] == "A" and c in r.inputs}
        outs = [(label[0], r.outcomes[c]) for label, _, r in runs
                if c in r.outcomes]
        a = [o for side, o in outs if side == "A"]
        if len(a_ins) > 1:
            nondet.append(c)
        elif len(set(ins)) > 1:
            inputs.append(c)
        elif len(set(a)) > 1:
            nondet.append(c)
        elif a and any(o != a[0] for side, o in outs if side == "B"):
            differing.append(c)
    return {"input_differs": inputs, "outcome_differs": differing,
            "nondeterministic": nondet}


def parity_cases(par: dict) -> frozenset[str]:
    return frozenset(c for v in par.values() for c in v)


def path_changes(runs: list[Run], reference: BenchRun) -> list[str]:
    """Cases of confirmation runs whose input or outcome is not the one the
    screening runs had."""
    return sorted({c for _, _, r in runs for c in r.seconds
                   if r.inputs.get(c) != reference.inputs.get(c)
                   or r.outcomes.get(c) != reference.outcomes.get(c)})


# ---------------------------------------------------------------------------
# Statistics: is B slower than A beyond the measured noise?
#
# Y[k][r] is the log CPU of a unit (a case, a workload's cases summed, the
# whole suite) in build k's process of round r.  Separate builds of the same
# source differ by a shift shared by all cases (heap layout), so the builds,
# not the processes, are the replicates: a unit's difference is judged
# against the variance of the build means, made of a global build shift
# (s_g2, from all cases), a unit-specific build variance (tau2, per level)
# and process noise (v, per unit, from the build x round residuals).
# ---------------------------------------------------------------------------

def _betacf(a: float, b: float, x: float) -> float:
    """Continued fraction of the regularised incomplete beta (Lentz)."""
    tiny = 1e-300
    c, d = 1.0, 1.0 - (a + b) * x / (a + 1)
    d = 1 / (d if abs(d) > tiny else tiny)
    h = d
    for m in range(1, 300):
        for num in (m * (b - m) * x / ((a + 2 * m - 1) * (a + 2 * m)),
                    -(a + m) * (a + b + m) * x /
                    ((a + 2 * m) * (a + 2 * m + 1))):
            d = 1 + num * d
            d = 1 / (d if abs(d) > tiny else tiny)
            c = 1 + num / c
            c = c if abs(c) > tiny else tiny
            h *= d * c
        if abs(d * c - 1) < 1e-15:
            break
    return h


def t_sf(t: float, df: float) -> float:
    """P(T > t) for Student's t with df degrees of freedom."""
    if math.isinf(t):
        return 0.0 if t > 0 else 1.0
    x = df / (df + t * t)
    a, b = df / 2, 0.5
    front = math.exp(math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
                     + a * math.log(x) + b * math.log1p(-x)) if x < 1 else 0
    if x < (a + 1) / (a + b + 2):
        tail = front * _betacf(a, b, x) / a
    else:
        tail = 1 - front * _betacf(b, a, 1 - x) / b
    return 0.5 * tail if t > 0 else 1 - 0.5 * tail


def t_isf(p: float, df: float) -> float:
    """The t with P(T > t) = p, for 0 < p < 0.5."""
    lo, hi = 0.0, 1.0
    while t_sf(hi, df) > p:
        hi *= 2
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if t_sf(mid, df) > p else (lo, mid)
    return hi


def unit_logs(runs: list[Run], members: dict[str, list[str]]
              ) -> dict[str, dict[str, list[float]]]:
    """{unit: {build: [log CPU per round]}}, a unit's CPU being one call of
    each of its member cases, summed."""
    out: dict[str, dict[str, list[float]]] = {u: {} for u in members}
    for label, _, r in sorted(runs, key=lambda x: (x[0], x[1])):
        for u, cs in members.items():
            out[u].setdefault(label, []).append(
                math.log(sum(r.seconds[c] for c in cs)))
    return out


def side_means(ys: dict[str, float]) -> tuple[float, float]:
    return tuple(statistics.fmean(v for k, v in ys.items() if k[0] == s)
                 for s in "AB")


def pooled_var(ys: dict[str, float]) -> float:
    """Variance of per-build values within each side, pooled (df: builds
    - 2)."""
    ma, mb = side_means(ys)
    ss = sum((v - (ma if k[0] == "A" else mb)) ** 2 for k, v in ys.items())
    return ss / (len(ys) - 2)


@dataclass
class UnitStats:
    mean_a: float       # mean log CPU over the A builds' means
    mean_b: float
    v: float            # process variance of one build's mean
    v_sub: float        # the same with each process's shift removed
    msb: float          # pooled between-build variance, shifts removed
    df_p: int

    @property
    def delta(self) -> float:
        return self.mean_b - self.mean_a


def residual_var(ys: dict[str, list[float]]) -> tuple[float, int]:
    """Two-way (build x round) residual variance of one build's mean over
    rounds, and its df."""
    labels = sorted(ys)
    k, r = len(labels), len(ys[labels[0]])
    bm = {l: statistics.fmean(ys[l]) for l in labels}
    rm = [statistics.fmean(ys[l][i] for l in labels) for i in range(r)]
    grand = statistics.fmean(bm.values())
    df = (k - 1) * (r - 1)
    return sum((ys[l][i] - bm[l] - rm[i] + grand) ** 2
               for l in labels for i in range(r)) / df / r, df


def unit_stats(ys: dict[str, list[float]], gkr: dict[str, list[float]]
               ) -> UnitStats:
    """gkr: each process's shift shared by all cases (zeros when none is
    known)."""
    zs = {l: [y - g for y, g in zip(v, gkr[l])] for l, v in ys.items()}
    v, df_p = residual_var(ys)
    v_sub, _ = residual_var(zs)
    ma, mb = side_means({l: statistics.fmean(x) for l, x in ys.items()})
    return UnitStats(ma, mb, v, v_sub,
                     pooled_var({l: statistics.fmean(x)
                                 for l, x in zs.items()}), df_p)


def process_shifts(cases: dict[str, dict[str, list[float]]]
                   ) -> dict[str, list[float]]:
    """Each process's median, over cases, of its log CPU's deviation from
    the case's mean: a shift shared by every case it ran."""
    centre = {c: statistics.fmean(x for xs in ys.values() for x in xs)
              for c, ys in cases.items()}
    labels = sorted(next(iter(cases.values())))
    rounds = len(next(iter(cases.values()))[labels[0]])
    return {l: [statistics.median(ys[l][i] - centre[c]
                                  for c, ys in cases.items())
                for i in range(rounds)]
            for l in labels}


def unit_build_noise(stats: list[UnitStats], df_g: int
                     ) -> tuple[float, float]:
    """(tau2, its effective df): the unit-specific build variance of a
    level, a precision-weighted mean of between-build minus process
    variance, the latter scaled so that its weighting by 1/v_sub leaves
    the estimate unbiased."""
    ws = [(1 / s.v_sub, s.msb - s.df_p / (s.df_p - 2) * s.v_sub)
          for s in stats if s.v_sub > 0]
    if not ws:
        return 0.0, float(df_g)
    sw = sum(w for w, _ in ws)
    return (max(0.0, sum(w * d for w, d in ws) / sw),
            df_g * sw * sw / sum(w * w for w, _ in ws))


@dataclass
class Noise:
    """Build-level noise measured in screening."""
    ka: int
    kb: int
    sg2: float                  # spread of the builds' mean shift
    df_g: int
    shift: float                # B's mean shift minus A's
    tau2: dict[str, float]      # per level: "cases", "workloads"
    df_tau: dict[str, float]


# Variance of log CPU below this is rounding, not measured noise.
NO_NOISE = 1e-18


def t_test(delta: float, parts: list[tuple[float, float]], k: float
           ) -> tuple[float, float, float]:
    """(se, df, p) of a one-sided test of delta > 0 whose variance is k
    times the sum of independent parts (variance, df), with
    Welch-Satterthwaite df."""
    var = sum(x for x, _ in parts)
    if var < NO_NOISE:
        return None, None, 1.0
    se = math.sqrt(k * var)
    df = var * var / sum(x * x / d for x, d in parts if x > 0)
    return se, df, t_sf(delta / se, df)


def excess_var(s: UnitStats, noise: Noise, level: str) -> float:
    """How far the unit's own between-build spread exceeds the level's."""
    return max(0.0, s.msb - (noise.tau2[level] + s.v_sub))


def test_slower(s: UnitStats, noise: Noise, level: str, sg2: float,
                v: float, excess: float) -> dict:
    """One-sided test of B slower than A for a case or workload, against
    the builds' shift spread sg2, the level's unit build variance, the
    unit's excess over it and process variance v."""
    k = 1 / noise.ka + 1 / noise.kb
    tau = (noise.tau2[level], noise.df_tau[level])
    se, df, p = t_test(s.delta, [(sg2 + excess, noise.df_g), tau,
                                 (v, s.df_p)], k)
    return {"A": math.exp(s.mean_a), "B": math.exp(s.mean_b),
            "ratio": math.exp(s.delta), "se": se, "df": df, "p": p}


def test_suite(ys: dict[str, list[float]]) -> dict:
    """Two-sample t-test of the builds' mean log suite CPU, B above A."""
    bm = {l: statistics.fmean(v) for l, v in ys.items()}
    ma, mb = side_means(bm)
    na = sum(l[0] == "A" for l in bm)
    pv = pooled_var(bm)
    se = math.sqrt(pv * (1 / na + 1 / (len(bm) - na))) if pv >= NO_NOISE \
        else None
    df = len(bm) - 2
    return {"A": math.exp(ma), "B": math.exp(mb), "ratio": math.exp(mb - ma),
            "se": se, "df": df,
            "p": t_sf((mb - ma) / se, df) if se else 1.0}


def groups(ids: list[str]) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for c in ids:
        out.setdefault(workload(c), []).append(c)
    return out


def screen_timings(runs: list[Run], ids: list[str]) -> dict:
    """Tests of every case, every workload and the suite ("*") from the
    screening rounds, and the build-level noise they were judged against.
    p_select leaves a run-wide slowdown out of a unit's change, so that it
    cannot hide a local one from candidate selection."""
    cases = unit_logs(runs, {c: [c] for c in ids})
    gkr = process_shifts(cases)
    g = {l: statistics.fmean(x) for l, x in gkr.items()}
    wl = unit_logs(runs, groups(ids))
    cstats = {c: unit_stats(ys, gkr) for c, ys in cases.items()}
    wstats = {w: unit_stats(ys, gkr) for w, ys in wl.items()}
    ka = sum(l[0] == "A" for l in g)
    df_g = len(g) - 2
    tc, dc = unit_build_noise(list(cstats.values()), df_g)
    tw, dw = unit_build_noise(list(wstats.values()), df_g)
    ga, gb = side_means(g)
    noise = Noise(ka, len(g) - ka, pooled_var(g), df_g, gb - ga,
                  {"cases": tc, "workloads": tw},
                  {"cases": dc, "workloads": dw})
    k = 1 / noise.ka + 1 / noise.kb

    def test(s: UnitStats, level: str) -> dict:
        tau = (noise.tau2[level], noise.df_tau[level])
        ex = excess_var(s, noise, level)
        _, _, p = t_test(s.delta - max(0.0, noise.shift),
                         [tau, (ex, noise.df_g), (s.v_sub, s.df_p)], k)
        return test_slower(s, noise, level, noise.sg2, s.v_sub, ex) | {
            "p_select": p}

    return {"noise": noise,
            "suite": test_suite(unit_logs(runs, {"*": ids})["*"]),
            "cases": {c: test(s, "cases") for c, s in cstats.items()},
            "workloads": {w: test(s, "workloads") for w, s in wstats.items()},
            "members": groups(ids)}


def anchors(screen: dict, counts: dict[str, int]) -> list[str]:
    """One fast case per workload (the most calls per timed batch), on
    distinct inputs whenever such a choice exists, rerun with the
    candidates so that confirmation also measures each build's shift."""
    order = {w: sorted(cs, key=lambda c: (-counts[c], c))
             for w, cs in sorted(screen["members"].items())}
    owner: dict[str, str] = {}
    pick: dict[str, str] = {}

    def place(w: str, seen: set[str]) -> bool:
        for c in order[w]:
            inp = c.rsplit("/", 1)[-1]
            if inp in seen:
                continue
            seen.add(inp)
            if inp not in owner or place(owner[inp], seen):
                owner[inp], pick[w] = w, c
                return True
        return False

    for w in order:
        if not place(w, set()):
            pick[w] = order[w][0]
    return sorted(pick.values())


def candidate(t: dict) -> bool:
    return t["p"] < 0.01 or t["p_select"] < 0.05


def to_confirm(screen: dict) -> tuple[list[str], list[str]]:
    """(candidate cases, candidate workloads), with every case of such
    workloads."""
    wls = sorted(w for w, t in screen["workloads"].items() if candidate(t))
    ids = {c for c, t in screen["cases"].items() if candidate(t)}
    for w in wls:
        ids.update(screen["members"][w])
    return sorted(ids), wls


def anchor_means(runs: list[Run], anchor_ids: list[str]
                 ) -> dict[str, tuple[float, int]]:
    """{build: (mean log CPU over the anchors and rounds, rounds)}."""
    ys = unit_logs(runs, {a: [a] for a in anchor_ids})
    return {l: (statistics.fmean(ys[a][l][i] for a in anchor_ids
                                 for i in range(len(ys[a][l]))),
                len(ys[anchor_ids[0]][l]))
            for l in ys[anchor_ids[0]]}


def confirm_timings(runs: list[Run], ids: list[str], wls: list[str],
                    noise: Noise, anchor_ids: list[str],
                    screen_runs: list[Run]) -> dict:
    """Tests of the candidate cases and workloads on the confirmation
    rounds' differences and process noise, against screening's unit build
    variance and the builds' shift spread pooled over the anchors' screening
    and confirmation rounds."""
    conf = anchor_means(runs, anchor_ids)
    sg2 = pooled_var({l: (rs * ms + conf[l][1] * conf[l][0])
                         / (rs + conf[l][1])
                      for l, (ms, rs) in anchor_means(screen_runs,
                                                      anchor_ids).items()})
    cases = unit_logs(runs, {c: [c] for c in ids})
    zero = {l: [0.0] * len(r) for l, r in next(iter(cases.values())).items()}
    members = groups(ids)
    wl = unit_logs(runs, {w: members[w] for w in wls})
    anch = unit_logs(runs, {a: [a] for a in anchor_ids})
    gkr = process_shifts(anch)

    def test(ys, level, u):
        # With two anchors, a unit's own anchor would halve its own shift.
        own = (lambda a: a == u) if level == "cases" else \
            (lambda a: workload(a) == u)
        shifts = (process_shifts({a: v for a, v in anch.items()
                                  if not own(a)})
                  if len(anch) == 2 and any(map(own, anch)) else gkr)
        s = unit_stats(ys, zero)
        ex = excess_var(unit_stats(ys, shifts), noise, level)
        return test_slower(s, noise, level, sg2, s.v, ex)

    return {"sg2": sg2,
            "cases": {c: test(ys, "cases", c) for c, ys in cases.items()},
            "workloads": {w: test(ys, "workloads", w)
                          for w, ys in wl.items()}}


def levels_alpha(alpha: float, screen: dict) -> dict[str, float]:
    """Per-test significance: alpha split 0.4 suite, 0.3 workloads, 0.3
    cases, each Bonferroni-corrected over all its units."""
    return {"suite": 0.4 * alpha,
            "workloads": 0.3 * alpha / len(screen["workloads"]),
            "cases": 0.3 * alpha / len(screen["cases"])}


def verdicts(screen: dict, confirm: dict | None, alpha: float) -> dict:
    """{"suite"|"workloads"|"cases": {unit: verdict}}: "regressed" when the
    suite's screening test, or a case's or workload's confirmation test,
    is significant at its corrected level; "unresolved" for a rerun unit
    significant when corrected only for the units rerun at its level, not
    for all."""
    a = levels_alpha(alpha, screen)
    out = {"suite": {}, "workloads": {}, "cases": {}}
    if screen["suite"]["p"] < a["suite"]:
        out["suite"]["*"] = "regressed"
    for level in ("workloads", "cases"):
        tested = (confirm or {}).get(level, {})
        for u, t in tested.items():
            if t["p"] < a[level]:
                out[level][u] = "regressed"
            elif t["p"] < 0.05 / len(tested):
                out[level][u] = "unresolved"
    return out


def sensitivity(t: dict, alpha_one: float) -> dict:
    """Approximate 95% upper bound on the slowdown, and the slowdown a
    test at alpha_one detects 9 times in 10 (taking the estimated SE as
    known), both as fractions; infinite when the run measured no noise
    or the bound exceeds the float range."""
    if not t["se"]:
        return {"upper": math.inf, "detectable": math.inf}

    def grow(x: float) -> float:
        return math.expm1(x) if x < 700 else math.inf

    return {"upper": grow(math.log(t["ratio"]) +
                          t_isf(0.05, t["df"]) * t["se"]),
            "detectable": grow((t_isf(alpha_one, t["df"]) +
                                t_isf(0.10, t["df"])) * t["se"])}


# ---------------------------------------------------------------------------
# Benchmark processes
# ---------------------------------------------------------------------------

def run_bench(clone: Path, outfile: Path, only: Path | None,
              counts: Path | None, args, seed: int | None = None
              ) -> BenchRun:
    lp = loadpath_file(clone, outfile.with_suffix(".loadpath.sml"))
    env = dict(os.environ, DEVCMP_BENCH_TARGET_MS=str(args.target_ms))
    for var, val in (("DEVCMP_BENCH_ONLY", only),
                     ("DEVCMP_BENCH_COUNTS", counts),
                     ("DEVCMP_BENCH_SEED", seed)):
        env.pop(var, None)
        if val is not None:
            env[var] = str(val)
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
        except OSError as e:
            out.write(f"\n*** devcompare: cannot run bin/hol: {e}\n")
            rc = -1
    return parse_bench(outfile.read_text(errors="replace"), rc)


def bench_rounds(builds: dict[str, Path], nrounds: int, outdir: Path,
                 only: list[str] | None, counts: Path, args,
                 seed_offset: int = 0) -> list[Run]:
    """nrounds rounds, one at a time, each starting a fresh benchmark
    process for every build at once, in an order rotating by round; every
    process runs the cases in its own seeded order, so that an effect of
    what ran before a case varies like process noise."""
    outdir.mkdir(parents=True, exist_ok=True)
    only_file = None
    if only is not None:
        only_file = outdir / "cases.txt"
        only_file.write_text("".join(c + "\n" for c in only))
    labels = sorted(builds)
    runs = []
    for i in range(1, nrounds + 1):
        order = labels[i % len(labels):] + labels[:i % len(labels)]
        with cf.ThreadPoolExecutor(len(order)) as ex:
            futs = [(l, ex.submit(run_bench, builds[l],
                                  outdir / f"{l}-{i}.out", only_file,
                                  counts, args,
                                  (seed_offset + i) * len(labels)
                                  + labels.index(l))) for l in order]
            runs += [(l, i, f.result()) for l, f in futs]
    return sorted(runs, key=lambda x: (x[0], x[1]))


def calibrate(clone: Path, outdir: Path, args
              ) -> tuple[BenchRun, list[str]]:
    """Calls per timed batch for every case, chosen by one process alone
    (bench.sml doubles n until a batch takes --target-ms), so that every
    build later times the same number of calls."""
    r = run_bench(clone, outdir / "calibrate.out", None, None, args)
    problems = [f"calibration: {p}" for p in
                run_problems([("A1", 0, r)], sorted(r.seconds))]
    return r, problems


def raw_samples(runs: list[Run]) -> dict[str, list[dict[str, float]]]:
    out: dict[str, list[dict[str, float]]] = {}
    for label, _, r in sorted(runs, key=lambda x: (x[0], x[1])):
        out.setdefault(label, []).append(r.seconds)
    return out


def unproved_replays(runs: list[Run]) -> list[str]:
    """proof/ cases some A process left unproved: they no longer replay a
    real proof on A, so they time something else."""
    return sorted({c for l, _, r in runs if l.startswith("A")
                   for c, o in r.outcomes.items()
                   if workload(c) == "proof" and outcome_kind(o) != "proved"})


def measure_simplifier(builds: dict[str, Path], report: Path, args) -> dict:
    """Calibrate call counts, screen every case in --rounds rounds, then
    rerun the candidates in --confirm-rounds fresh rounds."""
    bench = report / "bench"
    bench.mkdir(parents=True, exist_ok=True)
    log("timing: calibrating calls per case")
    cal, problems = calibrate(builds["A1"], bench, args)
    counts = cal.calls
    result = {"problems": problems, "parity": None, "alpha": args.alpha,
              "unproved_replays": unproved_replays([("A1", 0, cal)])}
    if problems:
        log(f"  timing incomplete: {problems[0]}")
        return result
    counts_file = bench / "counts.txt"
    counts_file.write_text("".join(f"{c} {n}\n" for c, n in
                                   sorted(counts.items())))
    log(f"timing: {args.rounds} rounds of {len(builds)} benchmark processes")
    runs = bench_rounds(builds, args.rounds, bench / "screen", None,
                        counts_file, args)
    expected = sorted(counts)
    reference = next(r for l, _, r in runs if l == "A1")
    problems += run_problems(runs, expected, counts)
    result |= {"cases": len(expected),
               "parity": parity(runs + [("A1", 0, cal)]),
               "kinds": {c: outcome_kind(o)
                         for c, o in reference.outcomes.items()},
               "samples": {"screen": raw_samples(runs)}}
    result["unproved_replays"] = unproved_replays(runs + [("A1", 0, cal)])
    if problems:
        log(f"  timing incomplete: {problems[0]}")
        return result
    # A case whose input or outcome differs between runs times different
    # computations: it is reported by parity and kept out of the timing.
    excluded = parity_cases(result["parity"])
    result["excluded"] = sorted(excluded)
    ids = [c for c in expected if c not in excluded]
    if not ids:
        problems.append(f"no case left to time: all {len(expected)} cases "
                        "differ between runs")
        log(f"  timing incomplete: {problems[-1]}")
        return result
    screen = screen_timings(runs, ids)
    result["screen"] = screen
    cands, wls = to_confirm(screen)
    confirm = None
    if cands:
        anch = result["anchors"] = anchors(screen, counts)
        rerun = sorted(set(cands) | set(anch))
        log(f"timing: confirming {len(cands)} cases (and {len(anch)} "
            f"anchors) in {args.confirm_rounds} rounds")
        cruns = bench_rounds(builds, args.confirm_rounds, bench / "confirm",
                             rerun, counts_file, args, args.rounds)
        result["samples"]["confirm"] = raw_samples(cruns)
        result["unproved_replays"] = unproved_replays(
            runs + [("A1", 0, cal)] + cruns)
        cproblems = run_problems(cruns, rerun, counts)
        if not cproblems:
            changed = path_changes(cruns, reference)
            if changed:
                cproblems = [f"{len(changed)} cases with another input or "
                             f"outcome than in screening, e.g. {changed[0]}"]
        if cproblems:
            problems.extend(f"confirmation: {p}" for p in cproblems)
        else:
            confirm = confirm_timings(cruns, cands, wls, screen["noise"],
                                      anch, runs)
        result["parity"] = parity(runs + [("A1", 0, cal)] + cruns)
        late = parity_cases(result["parity"]) - excluded
        if late:
            # Screening's tests included these cases; redo them without.
            confirm = None
            result["excluded"] = sorted(excluded | late)
            ids = [c for c in ids if c not in late]
            if not ids:
                del result["screen"]
                problems.append(f"no case left to time: all "
                                f"{len(expected)} cases differ between runs")
                return result
            screen = result["screen"] = screen_timings(runs, ids)
    result["confirm"] = confirm
    result["verdicts"] = verdicts(screen, confirm, args.alpha)
    v = result["verdicts"]
    log(f"  regressed: suite {'*' in v['suite']}, "
        f"{sum(x == 'regressed' for x in v['workloads'].values())} "
        f"workloads, {sum(x == 'regressed' for x in v['cases'].values())} "
        f"cases")
    return result


def timing_outcome(t: dict) -> tuple[bool, bool]:
    """(regressed, inconclusive) from measure_simplifier's result."""
    return (any(x == "regressed" for d in t.get("verdicts", {}).values()
                for x in d.values()), bool(t["problems"]))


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
                    help="jobs per build (two builds run at once)")
    ap.add_argument("--base-builds", type=int, default=4,
                    help="separate builds of A")
    ap.add_argument("--head-builds", type=int, default=3,
                    help="separate builds of B")
    ap.add_argument("--rounds", type=int, default=5,
                    help="screening rounds, each one process per build")
    ap.add_argument("--confirm-rounds", type=int, default=20,
                    help="fresh rounds that rerun the candidates")
    ap.add_argument("--alpha", type=float, default=0.05,
                    help="nominal chance that an unchanged B is reported "
                    "slower")
    ap.add_argument("--target-ms", type=float, default=25,
                    help="CPU milliseconds per timed batch of calls in "
                    "calibration, which sets every case's call count")
    ap.add_argument("--bench-timeout", type=float, default=3600,
                    help="seconds a benchmark process may run")
    ap.add_argument("--keep", action="store_true",
                    help="keep the clones this run built (a later run with "
                    "the same --work reuses them; reused clones are never "
                    "deleted)")
    args = ap.parse_args()
    for name in ("base_builds", "head_builds", "rounds", "confirm_rounds"):
        if getattr(args, name) < 2:
            ap.error(f"--{name.replace('_', '-')} needs at least 2, got "
                     f"{getattr(args, name)}")
    for name in ("target_ms", "bench_timeout"):
        if not 0 < getattr(args, name) < math.inf:
            ap.error(f"--{name.replace('_', '-')} must be positive and "
                     f"finite, got {getattr(args, name)}")
    if not 1e-9 <= args.alpha < 1:
        ap.error(f"--alpha must be at least 1e-9 and below 1, got "
                 f"{args.alpha}")

    repo = Path(git(args.repo, "rev-parse", "--show-toplevel"))
    args.main_repo = Path(git(repo, "rev-parse", "--path-format=absolute",
                              "--git-common-dir")).parent
    base = args.base or git(repo, "merge-base", "HEAD", "origin/develop")
    sha = {"A": git(repo, "rev-parse", "--verify", base + "^{commit}"),
           "B": git(repo, "rev-parse", "--verify", args.head + "^{commit}")}
    args.work = (args.work or repo / ".agent-files" / "devcompare-work")
    args.work = args.work.resolve()
    report = args.report.resolve()
    report_seq = report / "build-sequence"
    seqfile = args.seq.resolve() if args.seq else report_seq
    logs = report / "logs"
    for d in (args.work, report):
        d.mkdir(parents=True, exist_ok=True)
    for d in ("bench", "theory-diffs", "logs"):
        if (report / d).exists():
            shutil.rmtree(report / d)
    logs.mkdir()
    for f in ("summary.json", "timing.json", "timing-cases.csv", "REPORT.md",
              "corpus.diff", "corpus-A.out", "corpus-B.out"):
        (report / f).unlink(missing_ok=True)
    if (args.seq is None or not os.access(report_seq, os.F_OK) or
            seqfile != report_seq.resolve()):
        report_seq.unlink(missing_ok=True)
    if args.seq is None:
        report_seq.write_text(SRC_SEQUENCE)
    log(f"A = {sha['A']}  B = {sha['B']}  -j{args.jobs} per build")

    summary = {"A": sha["A"], "B": sha["B"], "jobs": args.jobs,
               "sequence": seqfile.read_text(),
               "timing_settings": {
                   "base_builds": args.base_builds,
                   "head_builds": args.head_builds, "rounds": args.rounds,
                   "confirm_rounds": args.confirm_rounds,
                   "alpha": args.alpha, "target_ms": args.target_ms}}
    new: list[Path] = []
    try:
        plan = plan_builds(args, sha, seqfile)
        log(f"building {sum(not r for *_, r in plan)} of {len(plan)} "
            "clones")
        with cf.ThreadPoolExecutor(2) as ex:
            built = {l: ex.submit(build_side, args, l, s, d, seqfile, logs,
                                  new)
                     for l, s, d, reused in plan if not reused}
            builds = [built[l].result() if l in built else
                      {"side": l, "dir": str(d), "exit": 0, "wall": 0.0,
                       "reused": True} for l, s, d, _ in plan]
        for b in builds:
            log(f"  {b['side']} {b['dir']}: " + ("reused" if b["reused"] else
                f"exit {b['exit']}, {b['wall']:.0f}s wall"))
        clones = {b["side"]: Path(b["dir"]) for b in builds}
        behaviour = compare_behaviour({"A": clones["A1"], "B": clones["B1"]},
                                      report, logs, args)
        failed = [b["side"] for b in builds if b["exit"] != 0]
        timing = (measure_simplifier(clones, report, args) if not failed
                  else {"problems": [f"not timed: build {', '.join(failed)} "
                                     f"failed"], "parity": None})
    except HarnessError as e:
        log(f"HARNESS FAILURE: {e}")
        summary["harness_error"] = str(e)
        (report / "summary.json").write_text(json.dumps(summary, indent=1))
        return 4
    finally:
        if not args.keep:
            for c in new:
                shutil.rmtree(c, ignore_errors=True)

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
    """timing.json: every sample, the tests and verdicts;
    timing-cases.csv: one line per case, for charts."""
    (report / "timing.json").write_text(json.dumps(
        {k: t.get(k) for k in ("samples", "screen", "confirm", "verdicts", "anchors",
                               "kinds")},
        indent=0, default=dataclasses.asdict))
    if "screen" not in t:
        return
    a = levels_alpha(t["alpha"], t["screen"])["cases"]
    lines = ["id,workload,kind,geomean_A_us,geomean_B_us,ratio_screen,"
             "p_screen,ratio_confirm,p_confirm,upper95,detectable,verdict"]
    for c, r in t["screen"]["cases"].items():
        cr = (t["confirm"] or {}).get("cases", {}).get(c)
        sens = sensitivity(cr or r, a)
        lines.append(",".join([
            c, workload(c), t["kinds"].get(c, ""), f"{r['A'] * 1e6:.2f}",
            f"{r['B'] * 1e6:.2f}", f"{r['ratio']:.4f}", f"{r['p']:.3g}",
            f"{cr['ratio']:.4f}" if cr else "",
            f"{cr['p']:.3g}" if cr else "",
            *(f"{x:.4f}" if math.isfinite(x) else "unknown"
              for x in (sens["upper"], sens["detectable"])),
            t["verdicts"]["cases"].get(c, "")]))
    (report / "timing-cases.csv").write_text("\n".join(lines) + "\n")


def pct(x: float) -> str:
    return f"{100 * x:+.1f}%" if math.isfinite(x) else "unknown"


def timing_section(t: dict, s: dict) -> list[str]:
    st = s["timing_settings"]
    L = ["## Simplifier timing", "",
         f"CPU per call in bench.sml's {t.get('cases', '?')} cases, call "
         f"counts calibrated once; {st['base_builds']} separate builds of A "
         f"and {st['head_builds']} of B, {st['rounds']} rounds of one "
         f"process per build; candidates (p < 0.01, or p < 0.05 beside "
         f"the run-wide slowdown) rerun in {st['confirm_rounds']} fresh rounds "
         f"with one fast anchor case per workload.  A slowdown counts only if "
         f"it stands out from the measured build-to-build and process "
         f"noise; the nominal chance that an unchanged B is reported slower "
         f"is {st['alpha']:g} per run (approximate: the noise is "
         f"estimated).", ""]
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
        L += ["Proof replays that some A process left unproved (they no "
              "longer replay the original proof):", ""]
        L += [f"- `{c}`" for c in t["unproved_replays"]]
        L.append("")
    if "screen" not in t:
        return L
    sc, cf_, v = t["screen"], t["confirm"] or {}, t["verdicts"]
    nz = sc["noise"]
    a = levels_alpha(st["alpha"], sc)
    su = sc["suite"]
    ss = sensitivity(su, a["suite"])
    L += [f"Measured noise (sd of one build's mean log CPU): build-to-build "
          f"shift shared by all cases {math.sqrt(nz.sg2):.2%} "
          f"({nz.df_g} df); per-case build variation "
          f"{math.sqrt(nz.tau2['cases']):.2%}, per-workload "
          f"{math.sqrt(nz.tau2['workloads']):.2%}"
          + (f"; build shift pooled with the anchors' confirmation rounds "
             f"{math.sqrt(cf_['sg2']):.2%}" if cf_ else "") + ".", "",
          f"- whole suite: B/A {su['ratio']:.4f} (p = {su['p']:.3g}): "
          f"**{v['suite'].get('*', 'not slower beyond noise')}**; at 95% "
          f"confidence slower by at most {pct(ss['upper'])}; this run "
          f"detects a suite-wide slowdown of about {pct(ss['detectable'])} "
          f"roughly 9 times in 10 (approximate)"]
    for level in ("workloads", "cases"):
        reg = sorted(u for u, x in v[level].items() if x == "regressed")
        unres = sorted(u for u, x in v[level].items() if x == "unresolved")
        L.append(f"- {level}: **{len(reg)} regressed**"
                 + (f", {len(unres)} unresolved (significant when corrected "
                    f"only for the {len(cf_[level])} rerun, not for all "
                    f"{len(sc[level])})" if unres else ""))
        for u in reg + unres:
            r, c = sc[level][u], cf_[level][u]
            L.append(f"  - `{u}` {v[level][u]}: screening B/A "
                     f"{r['ratio']:.3f} (p = {r['p']:.2g}), confirmation "
                     f"{c['ratio']:.3f} (p = {c['p']:.2g}; corrected level "
                     f"{a[level]:.2g})")
    def spread(tests: list[dict]) -> str:
        d = sorted(sensitivity(x, a["cases"])["detectable"] for x in tests)
        return (f"median {pct(d[len(d) // 2])}, quartiles "
                f"{pct(d[len(d) // 4])} to {pct(d[3 * len(d) // 4])}")

    L += ["", f"Approximate single-case slowdown one test at the corrected "
          f"case level detects 9 times in 10, ignoring the screening step: "
          f"at screening's precision {spread(list(sc['cases'].values()))}"
          + (f"; at confirmation's, over the {len(cf_['cases'])} rerun "
             f"cases, {spread(list(cf_['cases'].values()))}"
             if cf_.get("cases") else "") + ".", ""]
    counts: dict[str, Counter] = {}
    for c in sc["cases"]:
        counts.setdefault(workload(c), Counter())[t["kinds"][c]] += 1
    L += ["Workloads (CPU of one call of each of the workload's cases, "
          "summed; A, B and B/A are screening's geometric means over "
          "builds; at most = approximate per-workload 95% upper bound on the "
          "slowdown; detectable = "
          "approximate slowdown one test at the corrected level finds 9 "
          "times in 10, ignoring the screening step; both from the "
          "confirmation if the workload was rerun, else from screening):",
          "", "| workload | cases | outcomes | A ms | B ms | B/A | p screen | "
          "confirm B/A, p | at most | detectable |", "|---|---|---|---|---|"
          "---|---|---|---|---|"]
    for w, r in sorted(sc["workloads"].items()):
        c = cf_.get("workloads", {}).get(w)
        sens = sensitivity(c or r, a["workloads"])
        kinds = ", ".join(f"{k} {n}" for k, n in sorted(counts[w].items()))
        conf = f"{c['ratio']:.3f}, {c['p']:.2g}" if c else ""
        L.append(f"| `{w}` | {len(sc['members'][w])} | {kinds} | "
                 f"{r['A'] * 1e3:.1f} | {r['B'] * 1e3:.1f} | "
                 f"{r['ratio']:.3f} | {r['p']:.2g} | "
                 f"{conf} | "
                 f"{pct(sens['upper'])} | {pct(sens['detectable'])} |")
    cases = sc["cases"]
    for title, key in (("Largest B/A", lambda c: -cases[c]["ratio"]),
                       ("Smallest B/A", lambda c: cases[c]["ratio"])):
        L += ["", f"{title} cases (screening):", ""]
        L += [f"- `{c}` x{cases[c]['ratio']:.3f} "
              f"({cases[c]['A'] * 1e6:.0f} -> {cases[c]['B'] * 1e6:.0f} us; "
              f"p = {cases[c]['p']:.2g})"
              for c in sorted(cases, key=key)[:15]]
    L += ["", "Raw samples and tests: timing.json; per case: "
          "timing-cases.csv; process output: bench/."]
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
