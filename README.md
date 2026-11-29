# devcompare: branch vs develop, behaviour and build performance

Out-of-tree validation aid (never committed).  Usage, from a worktree:

    .agent-files/devcompare/devcompare.py --report DIR [--rounds 3] \
        [--base REV] [--head REV] [--jobs N] [--seq FILE] [--keep] \
        </dev/null

- A = `--base` (default `git merge-base HEAD origin/develop`), B = `--head`
  (default `HEAD`).  Each round clones both fresh with `git clone --shared`
  from the main worktree into `--work` (default
  `.agent-files/devcompare-work`), configures, and builds them concurrently
  with the full src/ sequence (`--seq` to change), `-j` half the cores each.
- Round 1 compares behaviour: theories built on each side; theory files
  that differ (modulo embedded parent hashes) are loaded and dumped
  structurally with `dump.sml` (theorems, hyps, tags, constants, types,
  parents, ThmSetData exports) and diffed, ignoring B-only lines listed in
  `ALLOWED_ADDITIONS` (#2236's `marker` constants `Split` and `ExcludeX`);
  `corpus.sml` (ordinary simp/tactic/decision-procedure calls) is run on
  both sides and diffed, with A run twice to exclude nondeterministic
  output.
- Performance: per-target child CPU seconds from Holmake's
  `.hol/build-logs/target-times`, all rounds.  Defaults: a target
  regresses at > 3% and >= 1s with full A/B separation; the whole build at
  a median per-round B/A ratio > 1% with every round > 1.
- Exit: 0 clean, |1 behaviour difference, |2 performance regression,
  4 harness failure.  `REPORT.md`, `summary.json`, diffs, corpus outputs,
  logs and per-round times go to `--report`.  Clones are deleted at the
  end unless `--keep`.

A src-only round costs about 4000 CPU-s per side.
