# BB(6) certified-acceleration deep search and sibling-certificate transfer

> **Status**: `IN-PROGRESS`.
> **Lean Library**: [`formal/AccelDeepSearch.lean`](../../formal/AccelDeepSearch.lean) (`formal/AccelDeepSearch/`)

## 1. Scope
- Route A: run the kernel-certified `next` maps of open `upstream/cryptids` holdouts far past published horizons, looking for `none` (a halting proof via `IsValidAcceleration.isHalt_iff`).
- Route B: transfer FAR closed-tape-language certificates from solved machines to open machines with the same transition table.

## 2. Tools
- `experiments/leanref/`: extracts `State`, `next`, `start` text from a cryptids file and compiles it natively (`lean -c`, `leanc`), so the certified function itself is executed.
- `experiments/sim/`: fast C ports (`s2.c`, `s3.c`, `s4.c`, `s5.c`) and the raw-TM cross-check `xcheck.py`.
- `experiments/triage/`: holdout/table grouping (`tables.py`), solved-sibling search (`solvedtables.py`), configuration-merge search (`merge.py`).
- `experiments/fetch_data.sh`: refreshes the community spreadsheet and holdout list.

## 3. Key Results
See [`journal/results.md`](./journal/results.md) (`OBS-001` to `OBS-008`) and [`journal/failed_approaches.md`](./journal/failed_approaches.md).

## 4. Verification
```bash
./scripts/verify_all.sh --problem accel-deep-search
```
