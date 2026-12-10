# Handoff Guide — BB(6) certified-acceleration deep search and sibling-certificate transfer

## 1. Current Status
- **Lean Library**: `formal/AccelDeepSearch.lean`, 9 audited theorems. Main: `M1RB0LE.isHalt_iff_pow_two` (`1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` halts iff some era value `X` has `X + 5 = 2^m`, `m ≥ 3`), built on the upstream `isHalt_iff_acceleration`.
- **Last Verified State**: `problems/accel-deep-search/verify.sh` passes (S2, S3, S5 certified maps match the raw TM).

## 2. Verified Facts & Architecture
- Deep-search results and informal halting criteria: `journal/results.md`.
- Long runs are reproducible with `sim/s3 <N> <report>` etc. and `leanref/build_all.sh <outdir> upstream/cryptids/BusyBeaver/BB6/Accelerations <lean-bin-dir> <experiments-dir>`.

## 3. Failed Approaches (Do Not Repeat)
- See `journal/failed_approaches.md` (`FAIL-001` to `FAIL-006`).

## 4. Concrete Next Steps
0. Shift-overflow bouncer counters (`experiments/data/sobc_holdouts.txt`, 22 open; shok-ing/bb6 found halts near 10^42 for two of them). Decode each counter region into tokens with `experiments/sobc/bwall.py` (example: `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` has wall `(101110)^k`, `k` grows every 6 bounces), model the counter as a transducer cascade fed one signal per bounce, and simulate hierarchically to find new halts.
1. Route B: obtain or regenerate the FAR DFA certificates of the four solved siblings in `OBS-008` and test whether any configuration on the open siblings' blank-tape runs is accepted.
2. If a certificate covers an open sibling, formalize the DFA closure in Lean on the shared table and transfer it.
3. Explain `OBS-005` (S3 parity pattern at the halting gate) with an invariant, or refute it with a longer run.
