# devcompare: branch vs develop, behaviour and simplifier speed

Out-of-tree validation aid for changes to HOL4's simplifier, kept outside
the HOL repository.  It answers two questions about a branch B against its develop
base A: does anything behave differently, and is any simplifier call
slower?  Usage, from a worktree:

    .agent-files/devcompare/devcompare.py --report DIR [--base REV] \
        [--head REV] [--jobs N] [--base-builds 4] [--head-builds 3] \
        [--rounds 5] [--confirm-rounds 20] [--alpha 0.05] \
        [--seq FILE] [--keep] </dev/null

- A = `--base` (default `git merge-base HEAD origin/develop`), B = `--head`
  (default `HEAD`).  A is built `--base-builds` (4) times and B
  `--head-builds` (3) times, each in its own `git clone --shared` in
  `--work` (default `.agent-files/devcompare-work`), configured and built
  with the full src/ sequence (`--seq` to change), two builds at a time,
  each with `-j N`, N = `--jobs` (default half the cores).  The builds only provide the HOLs; their time is
  not compared.  Separate builds are needed because two builds of the
  same source run at measurably different speeds (below).
- A clone built with `--keep` carries a marker with its commit and the hash of its
  build sequence.  A run reuses a clone in `--work` whose marker matches
  the commit and sequence it needs instead of building it again, if it is
  a repository of its own (not a symlink), still checked out at that
  commit with no tracked file changed; each clone serves one build.
  Clones the run built are deleted at the end unless `--keep`; reused
  clones are left in place.

## Behaviour

- Theories built on each side; theory files that differ (modulo embedded
  parent hashes) are loaded and dumped structurally with `dump.sml`
  (theorems, hyps, tags, constants, types, parents, ThmSetData exports) and
  diffed, ignoring B-only lines listed in `ALLOWED_ADDITIONS` (#2236's
  `marker` constants `Split` and `ExcludeX`, each allowed once).
- `corpus.sml` (ordinary simp/tactic/decision-procedure calls on the terms
  and goals in `corpus-inputs.sml`) is run on both sides and diffed, with A
  run twice to exclude nondeterministic output.
- Every benchmark case's outcome (below) must be the same on A and B.  A
  case whose input or outcome differs between any two runs is reported
  and left out of the timing, since its times are of different
  computations.

## Simplifier speed

`bench.sml` times simplifier calls in the built HOLs.  A case is one call
on one input, with a stable ID `<workload>/<input>`, e.g.
`asm/gvs/list.ALL_DISTINCT_APPEND`:

| workload | call | input |
|---|---|---|
| `conv/<simpset>` | `SIMP_CONV ss []`, ss = `bool_ss`, `std_ss`, `srw_ss()` and the theory's own (`list_ss`, `arith_ss`, `int_ss`, `real_ss`, ...) | a theorem statement |
| `rule/SIMP_RULE` | `SIMP_RULE ss thl`, theory's simpset and a short rewrite list of its lemmas | the theorem |
| `goal/{simp,rw,SIMP_TAC}` | tactic, no theorems | the statement as a goal |
| `thms/{simp,fs,gvs}` | tactic with the theory's rewrite list | the statement as a goal (fs, gvs: with its hypotheses as assumptions) |
| `asm/{ASM_SIMP_TAC,FULL_SIMP_TAC,fs,rfs,gs,gvs}` | assumption-using tactics | `!x. A1 /\ A2 ==> C` as the goal `C` under assumptions `A1`, `A2` |
| `ind/{simp,fs,gvs}` | tactic | the step goals of `Induct` on the statement (inductive hypothesis as assumption) |
| `heavy/{fs,gs,gvs,ASM_SIMP_TAC}` | tactic | one statement's goal with all the theory's other sampled statements and hypotheses as assumptions |
| `proof/<theory>.<name>` | a whole proof from HOL's own theory scripts, unchanged: simp-family calls with their original simpsets and rewrite lists, plus `Induct`/`Cases`/strip steps | the stored statement |
| `corpus/...` | `SIMP_CONV (srw_ss())` and `simp`, `fs`, `gs`, `gvs`, `rw`, `FULL_SIMP_TAC arith_ss` | the corpus terms and goals (small calls) |

Statements are eight theorems per theory, spread evenly by name, from
`bool`, `list`, `rich_list`, `arithmetic`, `pair`, `pred_set`, `option`,
`integer` and `real`.  Only APIs present on develop are used.  Three
kinds of input:

- real proofs: each `proof/` case times one whole proof's tactic, i.e.
  every simplifier call the script makes there, with its own rewrite
  lists, simpsets and the assumptions that arise.  A replayed proof runs
  in today's fully loaded context, so its simpset is not exactly the one
  the script saw;
- generated: the `conv/`, `rule/`, `goal/`, `thms/`, `asm/`, `ind/` and
  `heavy/` cases turn theorem statements into terms and goals;
- hand-written: the `corpus/` cases use the corpus's terms and goals.

A case's input, compared A against B, includes the theorems its call is
given (the rewrite list, or the lemmas a replayed proof names), so a
changed lemma takes the case out of the timing instead of timing two
different calls.  The simpsets themselves are not part of the input: a
branch that changes what `bool_ss`, `srw_ss()` or another simpset holds
is timed with its own simpsets, which is part of what it changes, and a
different result shows up as a different outcome.

What one timing covers, in CPU seconds (user + system, garbage collection
included) of a HOL process run with `--gcthreads 1`:

- building the conversion or tactic from its simpset and theorem list, as
  a proof script does at each use (`simp [th]` adds `th` to the simpset);
- applying it to the input;
- for tactics, closing each residual goal with `mk_thm` and applying the
  validation to get the theorem, as a finished proof would.

Loading, parsing the inputs, printing and comparing outcomes are outside
it.  Each case is run once untimed (warm-up; its outcome is the one
compared), then n calls are timed together and the time divided by n is
the sample.  n is fixed per case for the whole run: one calibration
process on the first A build doubles n until a batch takes at least
`--target-ms` (25 ms), and every timed process then uses those counts
(`bench/counts.txt`), so A and B, screening and confirmation, time the
same number of calls.  Failing calls (no change, unprovable goal) are
timed like the others.

## How a regression is decided

The noise this has to see through, measured on develop against itself:

- one process's time for one case varies by about 4–5% from process to
  process;
- each process also runs about 2% faster or slower than another as a
  whole, a shift shared by every case it runs;
- two builds of the same source differ by a shift shared by most cases,
  about 1% over the suite, and by smaller per-case differences (about
  0.4%).  Running more processes on the same builds can't average these
  away, so they are measured across builds.

The timing:

- `--rounds` (5) screening rounds.  Each round starts one benchmark
  process per build (seven with the defaults), all at once, in a rotated
  order, so every build sees the same load.  Each process runs the cases
  in its own seeded random order.  On the same builds, a case's B/A
  moved from 1.08 to 0.94 when only the calibrated call counts changed,
  which suggests (unverified) that a case's time depends on what ran
  before it in the process, such as heap state or where collections
  fall.  A fixed order would repeat any such effect in every round; a
  per-process order makes it vary like process noise.
- Every comparison is on log CPU: of a case, of a workload (one call of
  each of its cases, summed, so expensive calls weigh more than
  microsecond ones), and of the whole suite.  Its change is B's mean over
  its builds minus A's.
- The whole suite is compared by a one-sided two-sample t test on the
  builds' mean log suite CPU.
- A case or workload is tested on its whole change, against the variance
  of a side's mean: the spread between builds of one side of each
  build's shared shift (the median, over all cases, of how far a process
  is from the case's mean, averaged over the build's processes); the
  extra per-unit spread between builds (estimated over all cases, or all
  workloads, together, with each process's shift removed); how far the
  unit's own spread between builds exceeds that, so a unit that varies
  more between builds than most is not judged by the common spread
  (counted as build-shift spread, with its degrees of freedom); and
  the unit's process noise, with each process's shift removed, divided
  by the rounds.  The one-sided test uses a t distribution with
  Welch–Satterthwaite degrees of freedom.
- `--alpha` (0.05) is the nominal chance that some unchanged case,
  workload or the suite is reported slower: 0.4 α goes to the suite,
  0.3 α to the workloads and 0.3 α to the cases, each split evenly over
  all its tests (Bonferroni).  On synthetic runs with the measured noise
  structure the overall false-alarm rate stayed below α; the
  degrees-of-freedom approximation makes these levels approximate, not
  exact.
- Candidates for confirmation are picked more loosely: a case or
  workload with screening p < 0.01, or whose change, less any run-wide
  slowdown (the builds' mean shift, when B's is larger), stands out from
  its per-unit and process noise at p < 0.05.  So a run-wide slowdown
  can't hide a local one, and a run-wide speedup doesn't send unchanged
  cases to confirmation.
- Candidate cases, and every case of a candidate workload, are rerun in
  `--confirm-rounds` (20) fresh rounds on the same builds, with one fast
  case per workload as an anchor.  The anchors' screening and
  confirmation rounds together measure each build's shift again, more
  precisely.  Each candidate is tested on its confirmation change against
  that build-shift spread, screening's per-unit spread, the unit's own
  excess spread between builds in confirmation and its confirmation
  process noise, at the same corrected level as above.
  Significant there is a **regression**; significant at 0.05 divided by
  the number of units rerun at its level, but not for all, is
  **unresolved**;
  the rest are not flagged (see their upper bounds).  A significant suite
  is a regression on its own.
- Every process must exit 0, print a well-formed input, outcome and time
  for every case, with the calibrated call count, and end with `DONE`;
  every timed call must take the untimed call's path (raise an exception
  exactly when it did), and one more untimed call after them must give
  the same outcome.  A missing, partial, malformed or crashed run, a case
  without a time, or a confirmation run whose inputs or outcomes differ
  from screening's makes the result incomplete.

Not slower is not the same as equal.  For the suite and every case and
workload the report gives a 95% upper bound on its slowdown (B is at most
that much slower, given this noise) and the slowdown this run would
detect about 9 times in 10 at its corrected level.  The suite's
detectable slowdown is approximate (it takes the estimated noise as
known); for cases and workloads both are approximations, per unit and nominal: they take the
estimated noise as known, ignore the screening step, and for a rerun unit
use its confirmation after it was selected.  Both are "unknown" when the
run measured no noise for the unit (it is then never flagged).  An
unflagged unit with a
large detectable slowdown was measured too noisily to say much about it;
more builds (`--base-builds`, `--head-builds`) shrink the build part of
the noise, more rounds only the process part.  The report gives the
detectable single-case slowdown both at screening's precision and at
confirmation's, over the rerun cases.  The latter is the confirmation
test's power taken on its own, ignoring that screening picked the case
on the same builds; the chance that the whole checker catches a slowdown
of one case is lower, since screening may not select it.

## Exit status and report

Exit status bits: 1 behaviour difference (theories, corpus, build
failures, or benchmark inputs or outcomes differing A vs B); 2 simplifier
regression; 4 timing incomplete or inconclusive (a failed build leaves
the timing out) or harness failure.  0 is clean.
Unresolved candidates are listed in the report but don't set a bit: about
one in two runs of an unchanged B has one by chance.

`--report` gets:

- `REPORT.md`: verdicts, theory and corpus results, then the timing:
  the measured noise; the suite's verdict with its upper bound and
  detectable slowdown; regressed and unresolved workloads and cases with
  their screening and confirmation B/A and p; the median detectable
  single-case slowdown; one row per workload (cases, outcome counts, CPU
  on A and B, B/A and p on screening, B/A and p on confirmation, upper
  bound, detectable slowdown, the last two from the confirmation if the
  workload was rerun); the cases with the largest and smallest B/A;
- `timing.json`: every sample (per build and round), the tests and
  verdicts; `timing-cases.csv`: one line per case (geometric mean µs on
  A and B, B/A and p on screening and on confirmation, upper bound,
  detectable slowdown, verdict), for charts;
- `bench/`: each benchmark process's output and the calibrated counts;
- `summary.json`, theory and corpus diffs, logs.

## Controls

Run through the normal entry point at the defaults (4 builds of A, 3 of
B, 5 screening and 20 confirmation rounds), A being HOL develop at
fbf76579b5, on a shared, loaded 64-core machine, with the checker at
633d815 (later commits change only how malformed, partial and crashed
runs are handled):

| B | exit | suite B/A (95% at most) | regressed | unresolved | single case detectable after confirmation |
|---|---|---|---|---|---|
| develop again (7 separate builds) | 0 | 1.016 (+4.5%) | none | 1 workload | +6.8% |
| one call 25 µs (~4%) slower, run beside another run | 0 | 0.990 (+1.5%) | none: **missed** | none | +9.7% |
| the same, run alone | 0 | 1.012 (+2.4%) | none: **missed** | the planted case (+8.0%, p 0.0005) and 4 others | +6.2% |
| every `SIMP_QCONV` 3% slower | 2 | 1.024 (+5.3%) | 18 workloads, 168 cases | 5 workloads, 107 cases | +6.0% |
| HOL #2236 (9b2e77f646) | 2 | 0.973 (−0.0%) | 2 cases | 1 case | +9.6% |
| HOL #2236 again | 0 | 0.961 (−1.4%) | none | 1 case | +6.5% |

What they show: an unchanged B passed, a slowdown spread over many calls
was caught, and a single case slowed by about 4% was not: that is below
the single-case slowdown these runs detect 9 times in 10 (about 6–10%
after confirmation), so a slowdown of one call smaller than that can
pass.  The two cases flagged in the first #2236 run were not slower in
the second (B/A 0.96 and 0.94 there): one had another calibrated call
count in the second run, the other was slower in the first run's
confirmation but not its screening.  A likely cause, not yet checked: a
case's time depends on the process's heap state when it runs (what ran
before it, how many calls a batch makes), which is the same in every
round of a run, so such an effect repeats across rounds and builds
without being a property of the code.  Rerun flagged cases in a fresh
run before acting on them.

## Cost

The suite has about 1,200 cases.  One benchmark process takes about 95 CPU
seconds: loading, the untimed calls, and the timed batches (in the
calibration process each at least `--target-ms`, so at least 30 s in all;
later processes time the calibrated counts, which can come in under it).
One call of every case sums to about 1.4 s on develop, half of it in the 36 `heavy/gs` and `heavy/gvs`
calls.  A run builds seven HOLs (about 4000 CPU-s each for
src/, skipped for reused clones), then runs one calibration process, 35
screening processes and, if anything is a candidate, 140 confirmation
processes restricted to the candidates and anchors (each still loads
everything first: a round of seven took about 12 s of wall time in the
runs below).
