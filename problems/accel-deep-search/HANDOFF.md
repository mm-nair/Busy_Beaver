# Handoff Guide — BB(6) certified-acceleration deep search and sibling-certificate transfer

## 1. Current Status
- **Lean Library**: `formal/AccelDeepSearch.lean` (sentinel only; no machine theorem yet).
- **Last Verified State**: `problems/accel-deep-search/verify.sh` passes (S2, S3, S5 certified maps match the raw TM).

## 2. Verified Facts & Architecture
- Deep-search results and informal halting criteria: `journal/results.md`.
- Long runs are reproducible with `sim/s3 <N> <report>` etc. and `leanref/build_all.sh <outdir> upstream/cryptids/BusyBeaver/BB6/Accelerations <lean-bin-dir> <experiments-dir>`.

## 3. Failed Approaches (Do Not Repeat)
- See `journal/failed_approaches.md` (`FAIL-001` to `FAIL-006`).

## 4. Concrete Next Steps
1. Route B: obtain or regenerate the FAR DFA certificates of the four solved siblings in `OBS-008` and test whether any configuration on the open siblings' blank-tape runs is accepted.
2. If a certificate covers an open sibling, formalize the DFA closure in Lean on the shared table and transfer it.
3. Explain `OBS-005` (S3 parity pattern at the halting gate) with an invariant, or refute it with a longer run.
