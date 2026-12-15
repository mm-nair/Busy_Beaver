# Verified Results & Observations — `m-1RB0LB_1RC0LA_1LB0RD`

All computational observations below are cross-checked by [`../experiments/verify_recursive_stack.py`](../experiments/verify_recursive_stack.py) against the raw Turing machine transition table.

## 1. Safe Base-3 Affine Stack Laws

- **`OBS-001`** `[INFORMAL-PROOF]` `[OBSERVATION]` **Single `<B` reflection on clean `m`-layer stack**:
  For a clean `5`-separated stack `W | [a_0, a_1, ..., a_{m-1}]` with `a_0 >= 5`, `a_i >= 3^(m-1-i) + 5` (`1 <= i <= m-2`), and `a_{m-1} >= 5`:
  - `m = 1`: `W | [a_0] <B  ==>  W | [a_0 + 17] E>` (with boundary suffix `01`).
  - `m >= 2`: `W | [a_0, ..., a_{m-1}] <B  ==>  W | [a_0 + 18*3^(m-1), a_1 - 3^(m-2), ..., a_{m-2} - 3, a_{m-1} - 2] E>`.
- **`OBS-002`** `[INFORMAL-PROOF]` `[OBSERVATION]` **Full `T`-cycle reflection (`eval_B_cycles`)**:
  Each complete macro-cycle on a clean `m`-layer stack (`a_0 >= 5`, `a_i >= 3^(m-i) + 12` for `i >= 1`) satisfies:
  `[a_0, a_1, ..., a_{m-1}]  -->  [a_0 + 18 * 3^m * T, a_1 - 3^(m-1) * T, ..., a_{m-1} - 3 * T]`.
- **`OBS-003`** `[INFORMAL-PROOF]` `[OBSERVATION]` **Single `<A` reflection on clean `m`-layer stack**:
  - `m = 1`: `W | [a_0] <A  ==>  W' | [a_0 - 1] B>` (where `W'` returns to `W | [80, a_0 - 3]` on the next `<B`).
  - `m >= 2`: prepends a new base layer:
    `W | [a_0, ..., a_{m-1}] <A  ==>  W | [54*3^(m-1) - 28, a_0 - (3^(m-1) - 1), a_1 - 3^(m-2), ..., a_{m-1} - 2] B>`.

## 2. Period-44 Depth-3 Pump & Unbounded Pump Promotion

- **`OBS-004`** `[OBSERVATION]` **Exact Period-44 pump at depth `m = 3`**:
  For any `c >= 50`, 44 macro-cycles from `W | [296, 129, c]` return cleanly to `W | [296, 129, c + 21912]` (verified directly against the raw TM oracle for multiple values of `c`).
- **`OBS-005`** `[OBSERVATION]` **Unbounded recursive pump promotion**:
  Running the exact raw-TM-backed recursive simulator from the blank tape:
  - `#140` advances through recursive pump promotions `m = 3 -> 5 -> 7 -> ... -> 136` over 400 macro-iterations with zero halts.
  - `#318` advances through `m = 3 -> 5 -> 7 -> ... -> 103+` over 300+ macro-iterations with zero halts.
  - Because `a_0` and outer layers grow super-exponentially at each pump promotion, raw simulation cannot reach deep simultaneous-drain interactions.

## 3. Live Halting & Wall-Breaking Hazards (Crucial Structural Finding)

- **`OBS-006`** `[OBSERVATION]` **Concrete raw-TM halting configuration inside the stack language**:
  Starting the raw `#318` TM on `W | [30, 2, 1, 15]` entering from the right in state `B` reaches the undefined transition **`F1` (HALT)** in finite steps.
- **`OBS-007`** `[OBSERVATION]` **Concrete raw-TM wall-breaking configuration inside the stack language**:
  Starting the raw `#318` TM on `W | [30, 7, 3, 15]` entering from the right in state `B` exits past the left edge of `W` (corrupting the left wall invariant).
- **Consequence**: The halting state `F1` is *not* unreachable from the general `W | [a_0, ..., a_{m-1}]` language. It is triggered specifically when two adjacent interior counters `(a_i, a_{i+1})` drain near-simultaneously into the collision zone (roughly `a_i ~ 3 * a_{i+1}`). Proving non-halting therefore requires a global synchronization/residue invariant across unboundedly many stack layers and pump promotions.
