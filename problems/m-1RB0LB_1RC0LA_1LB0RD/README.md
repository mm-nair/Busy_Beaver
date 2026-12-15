# BB(6) Recursive Stack Cryptid (`1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---`)

> **Aliases**: `BB6_holdouts_515` `#318` (`BB6_unsolved_511` line `315`); 3-cycle `(A -> C -> B -> A)` start-state twin `BB6_holdouts_515` `#140` (`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`, `BB6_unsolved_511` line `139`)
> **Status**: `OPEN` (Research-only directory; no `problem.env` / Lean library yet, so `./scripts/verify_all.sh` ignores it)
> **Canonical Slug**: `m-1RB0LB_1RC0LA_1LB0RD` *(3-row prefix used because `1RB0LB_1RC0LA` collides with `#11`)*

## Overview

`#318` (`1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---`) and `#140` (`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`) share the **exact same transition table** up to the 3-cycle state relabeling `(A -> C -> B -> A)`, differing only in which state is the initial state (`A` vs `B` in `#318`'s labels). Both were selected during a 2026-12-14 sweep because they appeared among the simplest non-accelerated holdouts without an upstream reduction in `upstream/cryptids`.

Deep analysis established that both machines are **genuine unboundedly-deep recursive stack cryptids** rather than finite-state counters or simple CTL targets:

1. `[OBSERVATION]` Both `#318` and `#140` establish a clean left wall `W` and evolve a nested stack of `0111`-block counters separated by `011111` (`5`-separators), represented as `W | [a_0, a_1, ..., a_{m-1}]`.
2. `[INFORMAL-PROOF]` `[OBSERVATION]` On safe stacks (all `a_i` sufficiently large), each `B`-return cycle on an `m`-layer stack obeys an exact base-3 affine law (`a_0 += 18 * 3^m`, `a_i -= 3^(m-i)` for `i >= 1`), verified directly against the raw Turing machine.
3. `[OBSERVATION]` When interior counters hit `0`, `3`-runs collide into `5`- and `7`-separators, creating self-sustaining **recursive pumps** (first a Period-44 pump on 3-layer `[296, 129, c] -> [296, 129, c + 21912]`, then promoted `m = 5`, `m = 7`, `m = 9`, ... pumps) that continually push stack depth `m` upward (`#140` traced cleanly to `m = 136`, `#318` to `m = 103+` with zero halts).
4. `[OBSERVATION]` **Halting & wall-breaking hazards are live**: raw TM simulation confirms that simultaneous adjacent counter drain (`W | [30, 2, 1, 15] <B`) **halts** via `F1`, and `W | [30, 7, 3, 15] <B` **destroys the left wall `W`**. Thus a non-halting proof cannot use a local/finite-depth safety invariant; it must prove global non-synchronization of adjacent drains across all promoted pump depths.

## Reproducible Verification Script

Run the self-contained cross-check against the raw Turing machine (~1–2 seconds):

```bash
nix develop --command python3 problems/m-1RB0LB_1RC0LA_1LB0RD/experiments/verify_recursive_stack.py
```

## Directory Contents

- [`HANDOFF.md`](./HANDOFF.md) — Current status, obstructions, and next steps.
- [`journal/problem.md`](./journal/problem.md) — Exact TM specifications, twin isomorphism, and tape encoding.
- [`journal/results.md`](./journal/results.md) — Verified laws, Period-44 pump, pump promotion, and raw-TM halting/wall-breaking counterexamples.
- [`journal/failed_approaches.md`](./journal/failed_approaches.md) — Dead ends (finite-state CTL, naive single-depth safety invariants).
- [`experiments/verify_recursive_stack.py`](./experiments/verify_recursive_stack.py) — Standalone raw-TM cross-check of affine laws, Period-44 pump, and live halting/wall-breaking hazards.
