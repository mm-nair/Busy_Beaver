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
- **`OBS-006`** `[OBSERVATION]` (`experiments/micro116.py`): `highLevelNext` composes four simple moves. Write `β = 2a + 4`, `N = 2a + b + 8`, `D = N - 2β = b - 2a`.
  - Doubling (`D ≥ 2`): `β ↦ 2β`, `N ↦ N + 2`.
  - Reflection (`D ≤ -4`, `b` even): `(a, b) ↦ (a - 2 - b/2, 2b + 4)`, which is `β ↦ 2β - N` with `N` fixed.
  - Push (`C0`, `D ≤ -5`, `b` odd): `C0(a, b) ↦ C1(a - (b + 11)/2, 4, b + 4)`.
  - Pop (`C1`, `D ≤ -5`, `b` odd): `C1(a, b, c) ↦ C0(a - (b + 5)/2, 2b + 2c + 6)`.
  - Edges at `D ∈ {-3, ..., 1}`, with halting exactly at `D = 1` in mode `C0`.

  The model reproduces `highLevelNext` exactly for 3×10^5 steps. In the first 2×10^6 steps, a doubling or reflection accounts for all but about 50 moves.
  - So the bulk is the doubling map `β ↦ 2β mod N` on a slowly growing modulus.
  - `N - 8 = 2a + b` acts as a clock: it rises by 2 on almost every step. Push rewinds it to `|D| + 1`, and pop jumps it forward by `2c + 1`.
  - Since `a` is even on reachable states, `b` has the parity of `N`. With `N` even only doublings and reflections occur, `D` stays even, and halting (`D = 1`) is impossible.
  - The odd regime begins only at a `D = 0` event `C0(a, 2a) ↦ C0(0, 4a + 3)`. It is then one deterministic doubling chain from `β = 4`, which ends by halting, pushing at `β = 2^m`, or a few edge cases.
  - Up to `N ≈ 3.2×10^6`, `C0`-mode `D = 0` events occur only at `N = 16, 168, 992, 1856, 13312, 26336, 44672, 49912`. A halt needs such an event at `N ∈ {2^(j+3) - 2j - 2 : j odd} = {12, 56, 244, 1008, 4076, 16360, ...}`. The closest miss is 992 against 1008.
- **`OBS-007`** `[LEAN-LEMMA]` (`formal/Holdout116/Micro.lean`): the move lemmas, stated on `highLevelNext`.
  - `c0_reflect`, `c1_reflect`: `highLevelNext (C(a + m + 5, 2m + 2)) = highLevelNext (C(a + 2, 4m + 8))`.
  - `c0_push`: `highLevelNext (C0(a + m + 8, 2m + 1)) = highLevelNext (C1(a + 2, 4, 2m + 5))`.
  - `c1_pop`: `highLevelNext (C1(a + m + 5, 2m + 1, c + 1)) = highLevelNext (C0(a + 2, 4m + 2c + 10))`.
- **`OBS-008`** `[LEAN-LEMMA]` (`formal/Holdout116/Parity.lean`): parity reduction.
  - `evalM_oddLow_false_odd`, `evalM_oddLow_true`, `c1_oddLow`: odd-`b` `C0` outputs with `a ≠ 0` never come from even-`N` inputs or from `C1`.
  - `evalM_c0_odd_even`, `c0_odd_pred`: an odd-`b` `C0` output with `a ≠ 0` comes from a doubling step `C0(x, b + 2x + 2)` or from a chain start `C0(0, b + 8)`.
  - `odd_c0_origin`: every reachable odd-`b` `C0(a, b)` with `a ≠ 0` lies on a doubling chain from a reachable `C0(0, B + 2)` with `a = chainA (i+1) 0`.
  - `isHalt_iff_odd_chain_start`: the machine halts iff its high-level orbit reaches `C0(0, 1)` or `C0(0, 2^(i+4) - 2i - 9)` for some `i`. This proves `CONJ-002`.
