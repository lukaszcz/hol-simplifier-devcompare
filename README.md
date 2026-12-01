# devcompare: branch vs develop, behaviour and simplifier speed

Out-of-tree validation aid (never committed) for changes to HOL4's
simplifier.  It answers two questions about a branch B against its develop
base A: does anything behave differently, and is any simplifier call
slower?  Usage, from a worktree:

    .agent-files/devcompare/devcompare.py --report DIR [--base REV] \
        [--head REV] [--jobs N] [--pairs 5] [--confirm-pairs 10] \
        [--seq FILE] [--keep] </dev/null

- A = `--base` (default `git merge-base HEAD origin/develop`), B = `--head`
  (default `HEAD`).  Both are cloned fresh with `git clone --shared` into
  `--work` (default `.agent-files/devcompare-work`), configured and built
  concurrently with the full src/ sequence (`--seq` to change), `-j`
  `--jobs` each.  The builds only provide the two HOLs; their time is not
  compared.
- Clones are deleted at the end unless `--keep`.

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
different calls.

What one timing covers, in CPU seconds (user + system, garbage collection
included) of a HOL process run with `--gcthreads 1`:

- building the conversion or tactic from its simpset and theorem list, as
  a proof script does at each use (`simp [th]` adds `th` to the simpset);
- applying it to the input;
- for tactics, closing each residual goal with `mk_thm` and applying the
  validation to get the theorem, as a finished proof would.

Loading, parsing the inputs, printing and comparing outcomes are outside
it.  Each case is run once untimed (warm-up; its outcome is the one
compared), then batches of n calls are timed with n doubling until a batch
takes at least `--target-ms` (25 ms), and the last batch's time divided by
n is the sample.  Failing calls (no change, unprovable goal) are timed
like the others.

## How a regression is decided

- `--pairs` (5) pairs of fresh A and B processes each run the whole suite;
  the two processes of a pair start together, so they share the box's
  load; `--jobs` / 2 pairs run at once.  Each pair gives one B/A ratio
  per case.
- A case is flagged when its median ratio is above 1.10
  (`--case-threshold`) and every pair's ratio is above 1.  A workload
  (the CPU of one call of each of its cases, summed, in each process) and
  the whole suite (`*`) are flagged at 1.03 (`--workload-threshold`), so
  a small slowdown spread over many calls is caught even when no single
  call crosses 10%.  Summing by CPU weights a workload by its expensive
  calls, so microsecond calls don't dominate it.
- Flagged cases, and every case of a flagged workload, run again alone in
  `--confirm-pairs` (10) fresh pairs.  A case or workload flagged again by
  the same rule is a **regression**; one whose median is still above the
  threshold but with some pair not slower is **noisy**; the rest are
  **cleared**.
- Every process must exit 0, print a well-formed input, outcome and time
  for every case and end with `DONE`; every timed call must take the
  untimed call's path (raise an exception exactly when it did), and one
  more untimed call after them must give the same outcome.  A
  missing, partial, malformed or crashed run, a case without a time, a
  confirmation run whose inputs or outcomes differ from screening's, or
  a noisy or failed confirmation makes the result inconclusive.

## Exit status and report

Exit status bits: 1 behaviour difference (theories, corpus, build
failures, or benchmark inputs or outcomes differing A vs B); 2 simplifier
regression; 4 timing incomplete or inconclusive, or harness failure.  0 is
clean.

`--report` gets:

- `REPORT.md`: verdicts, theory and corpus results, then the timing:
  flagged workloads and cases with their screening and confirmation
  ratios per pair, one row per workload (cases, outcome counts, median
  CPU on A and B, B/A median and per pair), and the cases with the largest
  and smallest ratios;
- `timing.json`: every sample, screening and confirmation;
  `timing-cases.csv`: one line per case (median µs on A and B, ratios,
  verdict), for charts;
- `bench/`: each benchmark process's output (inputs, outcomes, times);
- `summary.json`, theory and corpus diffs, logs.

Reading a timing row (from the unchanged control below):
`| heavy/gs | 18 | open 14, proved 4 | 485.4 | 487.9 | 1.004 | 1.028 1.009
1.004 0.996 1.002 |` means one `gs` call on each of the 18 heavy goals
(14 left open, 4 proved) adds up to 485.4 ms of CPU on A and 487.9 ms on
B (medians over pairs), and the pairs disagree on which side is faster:
not flagged.  A flagged case reads `` `corpus/SIMP_CONV-srw/mod_add`
**regressed**: screening x1.317 (1.303 1.193 1.317 1.330 1.372);
confirmation x1.317 (1.329 1.286 ...) ``: slower in every pair of both
rounds, by a median above 10%.

Checked on develop `fbf76579b5`, by the full entry point, with this
checker at `16de029`:

- A against itself: exit 0.  One case of 1196 was flagged on screening
  (x1.114) and cleared on confirmation (x1.020); no workload was
  flagged; the suite's B/A was 1.003.
- A against a local commit adding 150 µs of CPU (about 30%) to
  `SIMP_CONV` on the one corpus term `(x + 10) MOD 5`: exit 2.  That
  case and its workload, `corpus/SIMP_CONV-srw` (x1.047), were flagged
  and confirmed as regressions (above); the one other case flagged on
  screening, a proof replay with one outlying pair (x3.27), was cleared
  on confirmation.

The suite has about 1,200 cases.  One benchmark process takes about 95 CPU
seconds, most of it loading and batching; the calls themselves sum to
about 1.4 s per call round on develop, half of it in the 36 `heavy/gs`
and `heavy/gvs` calls (rewriting and matching under many assumptions,
not a decision procedure).  A run builds both sides (about 4000 CPU-s
each for src/), then runs the benchmark in 10 processes, plus 20 more,
restricted to the flagged cases, if anything is flagged.
