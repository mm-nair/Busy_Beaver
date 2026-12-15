# BB(6) holdout structure survey, indices 151..510 (`hpc/jobs/bb6_mega_decider/BB6_unsolved_511.txt`)

> **Status**: `OPEN`. No machine was resolved. This directory holds the survey data, the screening tools, and the structural analysis of the cleanest candidate family.
> **Lean Library**: none. Nothing in this directory is a Lean theorem. No file under `formal/` was touched.

## 1. Scope

- Indices are 0-based line indices of `BB6_unsolved_511.txt`. Index `i` is file line `i + 1`. The first column of the file is the 515-list label, which differs from `i + 1` after the first few hundred lines.
- Surveyed: indices 151 to 510 except index 369 (label `#373`, `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---`), which is excluded by the task. That is 359 machines.
- 194 of the 359 appear in `upstream/cryptids` Accelerations (`StackReduction` 101, `FixedArityReduction` 33, `OneSidedWordStackReduction` 24, `WordRunReduction` 16, `SegmentedReduction` 10, `OdometerReduction` 8, `TransducerReduction` 2). Those are known cryptid reductions. The other 165 have no upstream reduction (column `upstream_family = NONE`).

## 2. Results

- `[OBSERVATION]` None of the 359 machines halts within 200,000 steps (`experiments/screen_structure.cpp`), and none within 2^30 = 1,073,741,824 steps (`experiments/growth_pow2.cpp`). None needed more than 2^26 tape cells per side.
- `[OBSERVATION]` Growth classes from tape extent between t = 2^24 and t = 2^30 (`survey_screen.tsv`, column `growth_class`): log 50, cube-root-like 35, sqrt-like 267, intermediate 5, linear-like 2.
- `[OBSERVATION]` Of the 50 log-growth machines, 22 have no upstream reduction. These are binary-counter or odometer type machines and are the best candidates for a closed-form proof.
- `[OBSERVATION]` The repo's `bb6_mega_decider` (BigramCPS, AdaptiveCTL, PrunedBBR, MacroRLE) with small parameters (`--max-b 4`, 512 leaves, depth 40) solves 0 of the 28 smallest log-growth NONE machines.
- `[OBSERVATION]` Finite-automaton closure certificates (`experiments/far_sat.py`, SAT via kissat, soundness re-checked by an independent fixpoint in `verify`): see `journal/results.md` for the sizes covered. No certificate was found.

## 3. Cleanest candidate: `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` (index 166, label `#167`)

See `journal/results.md`. Short version: the machine is a nested counter. It never halted in 1.2×10^10 raw steps, its left edge moves only at counter overflows (new minimum at t = 1275, 4,071,934 and 8,593,882,857), and it extends its right edge by exactly 3 cells per doubling of time. Between extensions it runs a counter on a word `W` (blocks of ones, all odd after the first) that advances through a restricted lexicographic order; rounds with tail `13 + 3j` do `2^j` increments (verified for the real run up to t = 2,098,539). Two counter overflows were observed (first extension event after each: t = 4,073,104 and t ≈ 8.594×10^9 ≈ 2^33); at an overflow the last word is frozen and a longer wall and a new counter are built. The epoch-to-epoch recursion is not yet derived, so no halt or non-halt proof exists.

## 4. Files

- `survey_screen.tsv`: one row per machine with the structure metrics and growth class.
- `experiments/`: reproducible tools (`screen_structure.cpp`, `growth_pow2.cpp`, `far_sat.py`, `runmod_dfa.py`, `counter_rounds.py`, `counter_checks.py`, `counter_ranks.py`, `extension_events.cpp`, `snapshot_at.cpp`, `tm.py`).
- `journal/results.md`, `journal/failed_approaches.md`: observations and dead ends.
- `HANDOFF.md`: next steps.

## 5. Reproduce

```bash
nix develop --command g++ -O2 -o /tmp/screen_structure problems/search-bb6-survey-151-510/experiments/screen_structure.cpp
nix develop --command g++ -O2 -o /tmp/growth_pow2 problems/search-bb6-survey-151-510/experiments/growth_pow2.cpp
/tmp/growth_pow2 30 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---
nix develop --command python3 -I problems/search-bb6-survey-151-510/experiments/counter_rounds.py 20 13 6
```
