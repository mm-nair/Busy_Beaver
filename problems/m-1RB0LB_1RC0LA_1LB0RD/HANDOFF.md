# Handoff Guide — BB(6) `m-1RB0LB_1RC0LA_1LB0RD` (`#318` & Twin `#140`)

> Follow repository-wide rules in [`../../AGENTS.md`](../../AGENTS.md) and [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md). This directory currently has no `problem.env` / Lean library, so `./scripts/verify_all.sh` ignores it.

## 1. Current Status
- **Primary TM (`#318`)**: `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` (`BB6_holdouts_515` ID `318`, `BB6_unsolved_511` line `315`)
- **Twin TM (`#140`)**: `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` (`BB6_holdouts_515` ID `140`, `BB6_unsolved_511` line `139`)
- **Status**: `OPEN` — confirmed **unboundedly-deep recursive stack cryptid** (`m = 3 -> 5 -> 7 -> ...` pump promotion) with live halting and wall-breaking hazards on adjacent simultaneous drain.
- **Verification**: `nix develop --command python3 problems/m-1RB0LB_1RC0LA_1LB0RD/experiments/verify_recursive_stack.py` passes all raw-TM cross-checks.

## 2. Verified Facts & Architecture
- **Twin equivalence** `[INFORMAL-PROOF]` `[OBSERVATION]`: The 3-cycle state relabeling `(A -> C, B -> A, C -> B)` maps `#318`'s entire transition table identically to `#140` (differing only in the initial state). Both enter the exact same `W | [a_0, ..., a_{m-1}]` stack language after their blank-tape warmups.
- **Safe affine stack laws** `[INFORMAL-PROOF]` `[OBSERVATION]`: On clean `5`-separated stacks `W | [a_0, ..., a_{m-1}]`, each single `B`-entry adds `18 * 3^(m-1)` to `a_0`, subtracts `3^(m-1-i)` from `a_i` (`1 <= i <= m-2`), and subtracts `2` from `a_{m-1}`; each full `T`-cycle adds `18 * 3^m * T` to `a_0` and subtracts `3^(m-i) * T` from `a_i` (`1 <= i <= m-1`).
- **Period-44 pump & promotion** `[OBSERVATION]`: At depth `m = 3`, `[296, 129, c]` repeats every 44 `B`-cycles with `c -> c + 21912`. As outer layers drain, higher-order pumps at `m = 5, 7, 9, ...` recursively activate and drive unbounded depth growth (`#140` reached `m = 136`, `#318` reached `m = 103+` with zero halts).
- **Live halting & wall-breaking hazards** `[OBSERVATION]`:
  - `W | [30, 2, 1, 15] <B` **halts** on the raw TM (`F1`).
  - `W | [30, 7, 3, 15] <B` **corrupts/breaks the left wall `W`** on the raw TM.

## 3. Failed Approaches & Obstructions
- See [`journal/failed_approaches.md`](./journal/failed_approaches.md).
- Any finite-depth or local-window invariant (including standard small-DFA CTL) is ruled out by unbounded pump promotion (`m -> infinity`) combined with live halting on adjacent simultaneous drains.

## 4. Concrete Next Steps
1. **Deprioritize for quick Lean resolution**: Because both `#318` and `#140` behave as genuine unbounded-depth Collatz-like stack cryptids with live adjacent-drain halting windows, prioritize cleaner combinatorial holdouts first (e.g., `m-1RB0RE_1LC0RA`, `m-1RB1LF_1LC1RD`, or `#167` from `search-bb6-survey-151-510`).
2. **If revisiting `#318` / `#140` later**:
   - Check whether the `3`-adic valuation / residue separation between adjacent counters `(a_i, a_{i+1})` across pump promotions forbids the simultaneous-drain congruence `a_i ≈ 3 * a_{i+1}` (or find a concrete long-horizon halt by accelerating `m = 5, 7, ...` pumps symbolically).
   - If a 3-adic anti-synchronization invariant holds across all odd pump depths, formalize the base-3 affine laws and Period-44 pump in Lean (`formal/M1RB0LB1RC0LA1LB0RD/`).
