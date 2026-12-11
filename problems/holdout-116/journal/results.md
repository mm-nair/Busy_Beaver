# Results — BB(6) Holdout #116

Machine `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`. Upstream certifies `highLevelNext` on `C0(a, b)` and `C1(a, b, c)` from `C0(0, 3)` (`isHalt_iff_highLevel_acceleration`).

- **`OBS-001`** `[OBSERVATION]`: Along the first 3×10^5 high-level steps (`experiments/stats.py`), every state has even `a`, every `C1` state has odd `c` (values 7, 53, 497, 851, 5145, 9979, 11933, 17173), and `C0` states have even `b` except in doubling chains. The orbit alternates 16 times between long `C0` and `C1` phases. Within a `C1` phase, `c` is constant.
- **`OBS-002`** `[OBSERVATION]`: For even `a = k + 2 ≥ 2`, the `C0` map is piecewise linear in `b`:
  - `b ≥ 2a + 2` gives the doubling step `C0(2a + 2, b - 2a - 2)`;
  - `b = 2a + 1` halts;
  - `b = 2a, 2a - 1, 2a - 2, 2a - 3` give `C0(0, 4a + 3)`, `C0(0, 4a + 5)`, `C0(0, 4a)`, `C0(2a, 0)`;
  - smaller even `b` (while `3b + 6 ≥ 2a`) gives the reflection `C0(2a - 2 - b, 3b + 6 - 2a)`;
  - smaller odd `b` enters the `C1` phase with `c = b + 4`.

  `C0(0, b + 2)` acts like `C0(2, b)`, and halting chain starts are exactly `C0(0, B)` with `B = 2^(n+3) - 2n - 7` (1, 7, 21, 51, 113, ..., up to 2×10^4).
- **`OBS-003`** `[LEAN-LEMMA]` (`formal/Holdout116/Chain.lean`):
  - `evalM_peel`, `evalM_bulk`: `evalM (k + j) u (b + 2j) = evalM k (u + 2j) b`.
  - `c0_double`: `C0(k + 2, 2k + 6 + r) → C0(2k + 6, r)`.
  - `c0_halt_edge`: `C0(k + 2, 2k + 5)` halts.
  - `c0_end_eq`, `c0_end_m1`, `c0_end_m2`, `c0_end_m3`: the four other chain-end outcomes.
  - `c0_chain`: `i` doubling steps from `C0(k + 2, chainSum i k + r)` reach `C0(chainA i k, r)`, with closed forms `chainA i k + 2 = 2^i (k + 4)` and `chainSum i k + 2i + 2(k + 4) = (k + 4) 2^(i+1)`.
  - `c0_zero_shift`: `C0(0, b + 2)` steps like `C0(2, b)`.
  - `halts_from_chain_start`: `C0(0, 2^(i+4) - 2i - 9)` halts for every `i`.

  Only the standard axioms are used.
- **`OBS-004`** `[LEAN-LEMMA]` (`formal/Holdout116/SecondStack.lean`): the second stack never empties.
  - `reachable_good`: every state reachable from `highLevelStart` that is a `C1(a, b, c)` has `c ≠ 0`.
  - `c1_never_halts`: `highLevelNext (C1 a b c) ≠ none` whenever `c ≠ 0`.
  - `isHalt_iff_reach_c0_halt`: the machine halts iff the orbit reaches some `C0(a, b)` with `highLevelNext (C0 a b) = none`.
- **`OBS-005`** `[LEAN-LEMMA]` (`formal/Holdout116/HaltSet.lean`): the exact one-step halting set.
  - `evalM_false_none`: with the flag off, `evalM k u b c` fails exactly when `b = 2k + 4`.
  - `c0_halt_iff`: `C0(a, b)` halts in one step iff `(a, b)` is `(0, 1)`, `(0, 7)`, `(1, 3)`, or `a ≥ 2` with `b = 2a + 1`.
  - `isHalt_iff_reach_halt_pair`: the machine halts iff its high-level orbit reaches one of those `C0` states.
