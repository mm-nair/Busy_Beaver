# Session 05 — Pure Base-3 Sector Coordinates, Exponential Underflow Strip, Safe Cascade Towers & Exact Era Halting Fibers

## Goals Addressed
1. Eliminate all remaining base-2/base-3 mixing on the invariant `a % 2 = 0` sector and test coupled synchronous base-3 regular languages (`FAIL-009`).
2. Sharpen post-underflow recovery from the linear cone `6x₁ + 6 ≤ d₁` to the exact exponential strip `3^(2x₁ + 2) + 3 ≤ 2d₁`, extending post-underflow non-halting guarantees from 1 step to arbitrary `(k + 1)`-step horizons (`k = Θ(x₁)`).
3. Compute the exact backward `evenNext` preimage DAG up to `M ≤ 25,000` and discover an exact two-way parametric formula for 1-era halting (`eraNext (.D x₀ d₀) = none`).

## Key Mathematical Discoveries & Lean 4 Formalizations (`formal/Holdout623/RecoveryAndBackward.lean`)
1. **Division-Free Pure Base-3 Coordinates (`highLevelNext_even_pure_base3`)**:
   - On `a % 2 = 0`, `highLevelNext (.D a d)` performs zero divisions or multiplications by `2`: every branch is a direct `drainB` call or affine shift in `(a, d)`.
2. **Exact Mass-Increment Formulas (`two_deltaA_add_theta_eq`, `evenNext_cascade_mass_eq`, `evenNext_turnaround_mass_eq`)**:
   - Proved exact zero-underflow mass increments in terms of `roundsL`.
3. **Exponential Underflow-Image Strip & Logarithmic Cone Uniqueness (`drainB_underflow_exp_bound`, `evenNext_underflow_exp_bound`, `predecessor_no_underflow_of_lt_pow3`, `evenNext_unique_predecessor_per_cone_of_lt_pow3`)**:
   - Every surviving harmless underflow lands in `3^(2x₁ + 2) + 3 ≤ 2d₁`; outside that exponentially thin strip (`2d' < 3^(2x' + 2) + 3`, `d' ≠ 14`), global in-degree in `EvenState` is at most `2` (`≤ 1` Cascade + `≤ 1` Turnaround predecessor).
4. **Arbitrary-Horizon Safe Cascade Towers (`cascade_safe_tower`, `post_underflow_multi_step_safe_tower`)**:
   - Whenever `5^k * (2d + 14) ≤ 2x`, `.D x d` executes `k` consecutive zero-underflow non-halting Cascade transitions, and every harmless underflow at large `x₁` guarantees `k + 1` (`k = Θ(x₁)`) consecutive safe transitions (`1` Turnaround + `k` Cascades).
5. **Coupled Base-3 DFA Obstruction (`FAIL-009`), Complete Backward DAG & Exact Era Halting Fibers (`experiments/*`)**:
   - Exact backward inverter verified on `97,347` states; complete backward DAG on `20,054` $\mathcal{H}_1$ states (`M ≤ 25,000`) has `58,192` states, `26,455` Garden-of-Eden leaves (`45.23%` height `0`), max height `21`, `0` hits on `(0, 7)`.
   - Coupled synchronous base-3 suffix classes exhibit `9/9`, `81/81`, `713/729` ($9^p$) Myhill–Nerode blowup (`FAIL-009`).
   - Discovered and verified with **0 mismatches across `2,042,397` Turnaround states** the exact parametric 1-era halting fiber formula `d₀ ∈ Base(x₀, d₀ % 2, r) + HaltAlpha(β_r)`.

## Phase 6B Formalization (`formal/Holdout623/EraFiber.lean`, 12 New Audited Theorems → 132 Total)
1. **Global Injectivity of `tauCas` (`tauCas_ge_three_mul`, `tauCas_injective`, `tauCasIter_injective`)**:
   - Proved that `tauCas : ℕ → ℕ` is globally injective across all of `ℕ` (always evaluating `psi` on the even parity sector and preserving `d % 2`).
2. **Exact Pairwise-Disjoint Parametric Cascade & Era Halting Fibers (`casBase2X_sub_deltaA_ge_minA`, `casBase2X_strict_gap`, `casBase2X_disjoint_lt`, `cascadeRun_eq_none_iff_fiber`, `eraFiberBase_disjoint_lt`, `eraNext_eq_none_iff_fiber`, `isDoesNotHalt_target_iff_avoids_era_fibers`, `isDoesNotHalt_568_iff_avoids_era_fibers`)**:
   - Proved that `casBase2X k d₁ ≤ 2 * x₁` and `eraFiberBase x₀ p k ≤ d₀` automatically imply zero preceding underflows throughout the entire cascade/era run, decomposing `eraNext (.D x₀ d₀) = none` into strictly disjoint parametric fibers and lifting directly to `IsDoesNotHalt target` and `IsDoesNotHalt target568`.
3. **Era Garden-of-Eden Preimage Law (`eraNext_d_eq_tauCasIter_of_lt_pow3`) & Multi-Era Backward Basin (`experiments/multi_era_backward_and_invariants_probe.py`)**:
   - Proved that every Turnaround state `.D x₁ d₁` outside `3^(2x₁+2) + 3 ≤ 2d₁` reached in one era must satisfy `d₁ = tauCasIter k (turnInitD x₀ (d₀ % 2))`.
   - Verified exact $O((\log d)^2)$ backward `eraNext` inversion (`0` mismatches on `121,200` targets / `271,800` sources): `1,700 / 2,934` (`57.94%`) of 1-era halting Turnaround states in `x₀ < 500, d₀ ≤ 6000` are Era Garden-of-Eden, backward tree depths contract by `≈ 0.45×` per era (max depth `10`), and `(0, 7)` is absent.
