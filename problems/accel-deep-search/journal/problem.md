# Problem Specification — BB(6) certified-acceleration deep search and sibling-certificate transfer

This is a multi-machine search problem, not a single holdout.

- **Holdout list**: `experiments/data/BB6_holdouts_515.txt` (bbchallenge list of 2026-11-30, 515 machines up to equivalence).
- **Targets, route A (deep search)**: every open holdout whose `upstream/cryptids` file defines a Level-B `next : State → Option State` with a kernel-checked `IsValidAcceleration`. For these, `IsHalt M ↔ CollatzHalts next start` is `[UPSTREAM-VERIFIED]`, so finding `next^n start = none` decides the machine as halting.
- **Targets, route B (sibling transfer)**: open holdouts that share a transition table (up to state relabelling and mirroring) with a machine already proved non-halting by a FAR closed-tape-language certificate. The certificate is a property of the table, so it may cover a later configuration of the open sibling.
- **Primary S3 machine**: `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` (`upstream/cryptids/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA.lean`), halting gate `C(0, 0, L, r, R)`.
