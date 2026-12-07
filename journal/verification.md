# Verification Log & Audit Protocol

## 1. Environment & Upstream Baseline Verification
- **OS / Hardware**: NixOS Linux, 20-thread Intel i9-10850K, 62 GiB RAM.
- **Nix Environment**: `/mnt/harddrive/Projects/Scraps/Busy_Beaver/flake.nix` (`flake.lock` pinned).
- **Lean Toolchain**: `leanprover/lean4:v4.35.0-rc4` (`commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364`, exact match with `upstream/cryptids/lean-toolchain`).
- **Upstream Commit**: `https://github.com/google-deepmind/cryptids` at `ab67d842db2f8a93efec9419fcdcb9ed19f495df` (`git -C upstream/cryptids status --porcelain` empty, 100% unmodified).
- **Automated Verification Suite**:
  - Commands: `./scripts/verify_all.sh --clean` (clean Lake rebuild + 173-theorem `#print axioms` audit + module-level `leanchecker` + Python cross-checks) and `./scripts/verify_all.sh --fresh-checker` (full transitive Mathlib + Cryptids + Holdout623 `.olean` replay, verified with exit code `0`).
  - Audited targets: **19 Lean targets** (`18` library modules in `formal/Holdout623/` + root `formal/Holdout623.lean`), **173 `#print axioms` checks**, zero `sorry`/`admit`/`sorryAx`/`axiom`/`native_decide`/`unsafe`, `leanchecker` replay on all 19 targets + `leanchecker --fresh Holdout623`, and 11 independent Python cross-check suites batched in single Nix invocation.

---

## 2. Independent Simulator Cross-Checks (`experiments/`)
1. **`experiments/sim_623.py`**:
   - Cross-checked recursive `evalA_spec` vs closed-form 3-adic `evalA_fast` across $9,000$ inputs: **100% exact match**.
   - Cross-checked raw Turing machine execution over $400,000+$ raw steps from blank tape against `highLevelNext`: **100% exact match**.
2. **`experiments/transducer_decomposition_probe.py`**:
   - Cross-checked exact conservation `2a' + d' = 2α + 3β + δ + 2L - U` across $10,000$ `(a, b, d)` triples, halting fiber cardinalities `|H(β)| ∈ {0..5}` across $\beta < 30,000$, and verified $U = 0$ on steps $1..8000$.
3. **`experiments/gauss_diophantine_probe.py`**:
   - Cross-checked $O(1)$-per-bit-run `evalA_fast` against `evalA_slow` across $10,000$ inputs (100% exact match) and executed $18,000$ exact `evenNext` steps (`5,521` bits $\approx 10^{1661}$, exit code `0`).
4. **`experiments/era_and_underflow_probe.py`** *(Session 2)*:
   - Cross-checked `drainBSingle == drainB`, sharp `psi` bounds + extremal families, `(theta + 2b + 2*roundsL) % 4 == 0`, two-parameter `harmlessB` survival beyond `2b < 7 * 3^a`, 97 post-underflow resets into `6x₁ + 6 ≤ d₁` with zero consecutive underflows, mod-54 Garden-of-Eden windows, universal turnaround `d % 2` alternation across 243 eras (`400` steps from `evenStart = .D 0 7`), exact ternary-Möbius Gauss cylinder excess `4 * 3^r / (3^(r+1) + 1)^2` and telescoping gap `3 / (3^(N+1) + 3)`, and 2D modular surjectivity + backward halting-tree contraction.
5. **`experiments/automata_and_basin_probe.py` & `experiments/msb_and_close_approach_probe.py`** *(Session 4)*:
   - Exhaustively verified universal 2-era growth `2 * M₂ ≥ 3 * M₀ + 15` across `521,102` turnaround states (`M₀ ≤ 2500`), zero harmless underflows inside any halting era across `M ≤ 8000`, exact backward `eraNext` basin density (`9,954 / 5,341,333` turnaround states up to `M ≤ 8000`), 2D halting density `halt1_dense_mod2D` across `M = 1..29`, and `4,000`-step specific-orbit MSB-prefix, digit-sum, 2-adic valuation, and close-approach scaling (`t * |2x_t - d_t| / M_t ≥ 0.097`).
6. **`experiments/backward_tree_and_psi_probe.py`, `experiments/base3_orbit_and_dfa_probe.py`, `experiments/small_seed_survival_and_dfa_probe.py` & `experiments/era_halting_fiber_probe.py`** *(Session 5 / Phase 6)*:
   - Verified exact $O(\log d')$ backward inverter `even_predecessors` against forward enumeration on `97,347` states ($M \le 1200$, `100%` match), computed the complete backward DAG on `20,054` $\mathcal{H}_1$ states up to $M \le 25{,}000$ (`58,192` states, `26,455` GoE leaves, max depth `21`), verified $9^p$ Myhill–Nerode suffix classes on coupled base-3 words, and verified the exact parametric 1-era halting fiber formula with `0` mismatches across `2,042,397` Turnaround states (`x_0 < 600, d_0 \le 4000`).
7. **`experiments/phase8_telescoping_and_bottcher_probe.py` & `experiments/phase8_halting_and_cone_probe.py`** *(Phase 8A)*:
   - Verified exact `casBase2X` and `eraFiberBase` telescoping, zero-underflow era mass conservation, rational Böttcher sequence monotonicity/parity-separation, projective `{cas, turn}` slope semigroup determinant/trace laws across `13,000` test cases (`0` mismatches), and audited `50,001` blank-left-tape seeds `.D 0 (2k + 1)` across `50` eras (`34` halts, all by Era `17`, `0` halts in Eras `18..50`, `5` high-era harmless-underflow survivors) plus exact `{-1, +1, +3}` digit-count laws.

---

## 3. Lean 4 Theorem & Transitive Axiom Audit Table (`formal/Holdout623.lean`)

Every exported theorem in `formal/Holdout623/` (173 audited theorems) uses **only** a subset of Lean 4's three standard foundational axioms `{propext, Classical.choice, Quot.sound}`.

| # | Lean Theorem Name | Module | `#print axioms` Closure |
|---|---|---|---|
| 1 | `Holdout623.stateInv_reachable` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `Holdout623.reachable_H_odd` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `Holdout623.isHalt_target_iff_reaches_odd_A_rem` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `Holdout623.isDoesNotHalt_target_iff_forall_odd_A_rem` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `Holdout623.highLevel_reachable_a_even` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `Holdout623.is_valid_even_acceleration` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `Holdout623.isHalt_iff_even_acceleration` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `Holdout623.isDoesNotHalt_iff_even_acceleration` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `Holdout623.evenNext_halt_two_steps_witness` | `Parity.lean` | `propext`, `Quot.sound` |
| 10 | `Holdout623.evalA_eq_none_iff` | `Shield.lean` | `propext`, `Quot.sound` |
| 11 | `Holdout623.drainB_ne_none_of_shield` | `Shield.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 12 | `Holdout623.highLevelNext_eq_none_corridor` | `Shield.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `Holdout623.highLevelNext_mass_strict_mono` | `Lyapunov.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `Holdout623.highLevelNext_acyclic` | `Lyapunov.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `Holdout623.isCryptid_623` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `Holdout623.isHalt_568_iff_623` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `Holdout623.isDoesNotHalt_568_iff_623` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `Holdout623.is_closed_pattern_set_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `Holdout623.has_collatz_reduction_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `Holdout623.isCryptid_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `Holdout623.is_valid_highLevel_acceleration_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `Holdout623.is_valid_even_acceleration_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `Holdout623.evenNext_mass_strict_mono` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 24 | `Holdout623.garden_of_eden_ten_halting_states` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `Holdout623.no_halt_below_googol` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `Holdout623.evenNext_reachesIn_mass_bound` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 27 | `Holdout623.exact_backward_basin_le_100` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `Holdout623.drainB_d_add` | `Transducer.lean` | `propext`, `Quot.sound` |
| 29 | `Holdout623.drainB_eq_none_iff_zero` | `Transducer.lean` | `propext`, `Quot.sound` |
| 30 | `Holdout623.drainB_shift_a` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `Holdout623.evenNext_cascade_even_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `Holdout623.evenNext_cascade_odd_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `Holdout623.evenNext_turnaround_even_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `Holdout623.evenNext_turnaround_odd_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `Holdout623.RelatedCryptids.isCryptid_746` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `Holdout623.RelatedCryptids.even_b_step_746` | `RelatedCryptids.lean` | `propext`, `Quot.sound` |
| 37 | `Holdout623.RelatedCryptids.isHalt_746_iff_reaches_expTarget` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `Holdout623.RelatedCryptids.isDoesNotHalt_746_iff_avoids_expTarget` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `Holdout623.RelatedCryptids.isCryptid_644` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `Holdout623.RelatedCryptids.odd_d_step_644` | `RelatedCryptids.lean` | `propext`, `Quot.sound` |
| 41 | `Holdout623.RelatedCryptids.reload_safe_644` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `Holdout623.RelatedCryptids.isHalt_644_iff_reaches_base4Target` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `Holdout623.RelatedCryptids.isDoesNotHalt_644_iff_avoids_base4Target` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 44 | `Holdout623.drainBSingle_eq_drainB` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 45 | `Holdout623.drainB_d_ge_three_mul` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 46 | `Holdout623.drainB_a_lt_add_b` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 47 | `Holdout623.theta_eq_two_roundsL_sub_deltaA` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 48 | `Holdout623.drainB_eq_of_ge_minA` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 49 | `Holdout623.minA_le_of_parity_pow3` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 50 | `Holdout623.theta_and_roundsL_le_of_pow3` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 51 | `Holdout623.psi_sharp_sandwich` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 52 | `Holdout623.psi_extremal_low` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 53 | `Holdout623.psi_extremal_high` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 54 | `Holdout623.psi_injective_of_parity` | `SingleLayer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 55 | `Holdout623.drainB_zero_pow3_sub_one` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 56 | `Holdout623.drainB_harmlessB` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 57 | `Holdout623.drainB_zero_six_mul_recovery` | `Underflow.lean` | `propext`, `Quot.sound` |
| 58 | `Holdout623.drainB_underflow_a_le` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 59 | `Holdout623.drainBEven_post_underflow_safe` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 60 | `Holdout623.evenNext_no_consecutive_underflows` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 61 | `Holdout623.predecessor_of_halt1_no_underflow` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 62 | `Holdout623.halt1_unique_predecessor_per_cone` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 63 | `Holdout623.isDoesNotHalt_of_invariant_allowing_underflow` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 64 | `Holdout623.unbounded_garden_of_eden_halting_states` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 65 | `Holdout623.infinite_garden_of_eden_halting_sequence` | `Underflow.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 66 | `Holdout623.evenNext_even_cascade_mass_law` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 67 | `Holdout623.evenNext_odd_cascade_mass_law` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 68 | `Holdout623.evenNext_even_turnaround_mass_law` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 69 | `Holdout623.evenNext_odd_turnaround_mass_law` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 70 | `Holdout623.evenNext_cascade_projective_bound` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 71 | `Holdout623.evenNext_turnaround_projective_bound` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 72 | `Holdout623.evenNext_cascade_x_lt` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 73 | `Holdout623.is_valid_era_acceleration` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 74 | `Holdout623.isHalt_iff_era_acceleration` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 75 | `Holdout623.isDoesNotHalt_iff_era_acceleration` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 76 | `Holdout623.cascadeIter_shift_x` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 77 | `Holdout623.eraNext_turnaround_parity_flip` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 78 | `Holdout623.ternaryMobius_maps_unit_interval` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 79 | `Holdout623.ternaryMobius_perron_frobenius_gauss` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 80 | `Holdout623.ternaryMobius_preserves_gauss_ratio` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 81 | `Holdout623.eraBoundary_strict_mono` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 82 | `Holdout623.eraBranch_uniform_expansion` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 83 | `Holdout623.eraCylinder_gaussRatio_excess` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 84 | `Holdout623.eraCylinder_telescoping_limit_gap` | `Era.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 85 | `Holdout623.theta_mod_four_law` | `Valuation.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 86 | `Holdout623.predecessor_no_underflow_of_lt_cone` | `Valuation.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 87 | `Holdout623.evenNext_unique_predecessor_per_cone_of_lt` | `Valuation.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 88 | `Holdout623.psi_surjective_mod` | `Valuation.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 89 | `Holdout623.tauCas_surjective_mod` | `Valuation.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 90 | `Holdout623.evenNext_surjective_mod2D` | `Valuation.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 91 | `Holdout623.drainB_zero_pow3_trichotomy` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 92 | `Holdout623.eraNext_eq_some_of_harmless_underflow` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 93 | `Holdout623.cascadeRun_eq_none_imp_pure_zero_underflow` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 94 | `Holdout623.eraNext_eq_none_imp_noUnderflowAt` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 95 | `Holdout623.garden_of_eden_zero_zero` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 96 | `Holdout623.evenStart_unique_predecessor` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 97 | `Holdout623.drainB_two_a_add_d_ge` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 98 | `Holdout623.eraNext_turnaround_bounds` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 99 | `Holdout623.eraNext_two_step_exponential_growth` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 100 | `Holdout623.era_even_steps_exp_growth` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 101 | `Holdout623.exists_halt_mod_pow3` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 102 | `Holdout623.halt1_dense_mod2D` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 103 | `Holdout623.orbit_reaches_large_both_of_nonhalt` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 104 | `Holdout623.ctlCheck_target_eq_false` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 105 | `Holdout623.ctlCheck_target568_eq_false` | `GrowthAndAutomata.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 106 | `Holdout623.highLevelNext_even_pure_base3` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 107 | `Holdout623.two_deltaA_add_theta_eq` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 108 | `Holdout623.evenNext_cascade_mass_eq` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 109 | `Holdout623.evenNext_turnaround_mass_eq` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 110 | `Holdout623.drainB_underflow_exp_bound` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 111 | `Holdout623.evenNext_underflow_exp_bound` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 112 | `Holdout623.predecessor_no_underflow_of_lt_pow3` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 113 | `Holdout623.evenNext_unique_predecessor_per_cone_of_lt_pow3` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 114 | `Holdout623.theta_le_add_four` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 115 | `Holdout623.psi_le_four_mul_add_four` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 116 | `Holdout623.minA_le_self` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 117 | `Holdout623.deltaA_linear_bounds` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 118 | `Holdout623.evenNextSteps_ne_none_of_safe` | `RecoveryAndBackward.lean` | `propext`, `Quot.sound` |
| 119 | `Holdout623.cascade_safe_tower` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 120 | `Holdout623.post_underflow_multi_step_safe_tower` | `RecoveryAndBackward.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 121 | `Holdout623.tauCas_ge_three_mul` | `EraFiber.lean` | `propext`, `Quot.sound` |
| 122 | `Holdout623.tauCas_injective` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 123 | `Holdout623.tauCasIter_injective` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 124 | `Holdout623.casBase2X_sub_deltaA_ge_minA` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 125 | `Holdout623.casBase2X_strict_gap` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 126 | `Holdout623.casBase2X_disjoint_lt` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 127 | `Holdout623.cascadeRun_eq_none_iff_fiber` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 128 | `Holdout623.eraFiberBase_disjoint_lt` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 129 | `Holdout623.eraNext_eq_none_iff_fiber` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 130 | `Holdout623.eraNext_d_eq_tauCasIter_of_lt_pow3` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 131 | `Holdout623.isDoesNotHalt_target_iff_avoids_era_fibers` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 132 | `Holdout623.isDoesNotHalt_568_iff_avoids_era_fibers` | `EraFiber.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 133 | `Holdout623.turnInitD_mod_two` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 134 | `Holdout623.turnInitD_injective` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 135 | `Holdout623.casBase2X_succ_sub` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 136 | `Holdout623.eraFiberBase_succ_sub` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 137 | `Holdout623.eraFiberBase_mod_two` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 138 | `Holdout623.eraFiberBase_partition` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 139 | `Holdout623.cascadeRun_closed_form_zero` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 140 | `Holdout623.cascadeRun_closed_form_succ` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 141 | `Holdout623.eraNext_closed_form_zero` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 142 | `Holdout623.eraNext_closed_form_succ` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 143 | `Holdout623.eraNext_backward_reconstruction` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 144 | `Holdout623.eraNext_unique_preimage_of_r` | `EraReturnMap.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 145 | `Holdout623.casOffset_add_two_eq_dTilde` | `DiagonalizedEra.lean` | `propext`, `Quot.sound` |
| 146 | `Holdout623.dTilde_tauCas` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 147 | `Holdout623.dTilde_turnInitD` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 148 | `Holdout623.isCascadeState_iff_euclidean` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 149 | `Holdout623.isCascadeState_false_iff_turnGap_pos` | `DiagonalizedEra.lean` | `propext`, `Quot.sound` |
| 150 | `Holdout623.eraNext_zero_underflow_zero_turnGap` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 151 | `Holdout623.eraNext_zero_underflow_succ_turnGap` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 152 | `Holdout623.drainBResets_eq_zero_of_ge_minA` | `DiagonalizedEra.lean` | `propext`, `Quot.sound` |
| 153 | `Holdout623.drainB_parity_reset_law` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 154 | `Holdout623.noUnderflowAt_turnaround_iff_turnGap` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 155 | `Holdout623.isDoesNotHalt_of_two_sided_fiber_separation` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 156 | `Holdout623.isDoesNotHalt_568_of_two_sided_fiber_separation` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 157 | `Holdout623.base3GaussDenom_succ` | `DiagonalizedEra.lean` | `propext`, `Quot.sound` |
| 158 | `Holdout623.base3Gauss_perron_frobenius_term` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 159 | `Holdout623.base3Gauss_perron_frobenius_sum` | `DiagonalizedEra.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 160 | `Holdout623.two_casBase2X_telescoped` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 161 | `Holdout623.two_eraFiberBase_telescoped` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 162 | `Holdout623.eraNext_zero_underflow_zero_mass_eq` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 163 | `Holdout623.eraNext_zero_underflow_succ_mass_eq` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 164 | `Holdout623.bottcherApprox_tauCas` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 165 | `Holdout623.bottcherApprox_step_diff` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 166 | `Holdout623.bottcherApprox_mono` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 167 | `Holdout623.bottcherApprox_strict_mono_parity` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 168 | `Holdout623.slopeMat_mod_three` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 169 | `Holdout623.slopeMat_det_pow3` | `BottcherAndTelescoping.lean` | `propext`, `Quot.sound` |
| 170 | `Holdout623.slopeApply_sum_lt_pow3` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 171 | `Holdout623.slopeApply_mass_ge` | `BottcherAndTelescoping.lean` | `propext`, `Quot.sound` |
| 172 | `Holdout623.slopeSemigroup_no_integer_eigenvalue` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 173 | `Holdout623.no_affine_ray_closed_evenNext` | `BottcherAndTelescoping.lean` | `propext`, `Classical.choice`, `Quot.sound` |

---

## 4. Machine-Chain Soundness Checklist

1. **Exact Machine Identity**:
   - `#623`: `BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.target` (`load_rle_machine% "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA"`).
   - `#568`: `Holdout623.machine568.toBB` (`load_rle_machine% "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC"`).
   - `#746`: `BusyBeaver.M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA.target`.
   - `#644`: `BusyBeaver.M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE.target`.
2. **Blank-Tape Initial Configuration**: All machine-level theorems refer to upstream `init []` via `IsHalt` / `IsDoesNotHalt` in `BusyBeaver/Basic.lean`.
3. **Unbroken Verified Chain**: Every accelerated reduction theorem (`is_valid_even_acceleration`, `is_valid_era_acceleration`, `is_valid_even_acceleration_568`, `isDoesNotHalt_of_invariant_allowing_underflow`, `isDoesNotHalt_746_iff_avoids_expTarget`, `isDoesNotHalt_644_iff_avoids_base4Target`) connects directly to `IsHalt` and `IsDoesNotHalt` through `IsValidAcceleration` without modifying any upstream definition.
