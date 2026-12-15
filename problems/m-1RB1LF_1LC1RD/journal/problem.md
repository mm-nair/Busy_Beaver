# Problem Specification — BB(6) Holdout #10

- **TM Standard Text**: `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`
- **Index**: line 10 of `problems/accel-deep-search/experiments/data/BB6_holdouts_515.txt` and of `hpc/jobs/bb6_mega_decider/BB6_unsolved_511.txt`.
- **Upstream File**: none. The machine does not appear anywhere in `upstream/cryptids/` (checked with `HHH` spelling).
- **Start**: state `A` on the all-blank tape.
- **Halting gate**: `E1` is the only undefined transition.

## Transition table

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LF |
| B | 1LC | 1RD |
| C | 1RA | 1LA |
| D | 0RA | 0RE |
| E | 0RC | halt |
| F | 1RF | 0LC |

## Local halting conditions (hand derivation, checked by simulation)

`E` is entered only from `D1`, `D` only from `B1`, `B` only from `A0`. Each of these local patterns halts within a few steps:

- `[A0] 1 1 1`
- `[B1] 1 1`, `[D1] 1`
- `0 [C1] 1 1` (C on the first cell of a run of at least three 1s)
- `[C0] 0 1 1 1`, `[D0] 0 1 1 1`
- `[B1] 0 0 0 1` (a gap of three zeros reached by `B`)

## Twin

Holdout #72 (`1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---`) has the same macro dynamics mirrored left/right (accumulator at the left end, prefix stack on the right). It is not a state relabelling of #10.
