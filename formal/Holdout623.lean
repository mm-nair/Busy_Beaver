import Holdout623.StateInvariant
import Holdout623.Parity
import Holdout623.Shield
import Holdout623.Lyapunov
import Holdout623.Sibling568
import Holdout623.Cascade
import Holdout623.Transducer
import Holdout623.RelatedCryptids
import Holdout623.SingleLayer
import Holdout623.Underflow
import Holdout623.Era
import Holdout623.Valuation
import Holdout623.GrowthAndAutomata
import Holdout623.RecoveryAndBackward
import Holdout623.EraFiber
import Holdout623.EraReturnMap
import Holdout623.DiagonalizedEra
import Holdout623.BottcherAndTelescoping
import Holdout623.DigitCountAndAffRLE

-- Session 1 core theorems (43)
#print axioms Holdout623.stateInv_reachable
#print axioms Holdout623.reachable_H_odd
#print axioms Holdout623.isHalt_target_iff_reaches_odd_A_rem
#print axioms Holdout623.isDoesNotHalt_target_iff_forall_odd_A_rem
#print axioms Holdout623.highLevel_reachable_a_even
#print axioms Holdout623.is_valid_even_acceleration
#print axioms Holdout623.isHalt_iff_even_acceleration
#print axioms Holdout623.isDoesNotHalt_iff_even_acceleration
#print axioms Holdout623.evenNext_halt_two_steps_witness
#print axioms Holdout623.evalA_eq_none_iff
#print axioms Holdout623.drainB_ne_none_of_shield
#print axioms Holdout623.highLevelNext_eq_none_corridor
#print axioms Holdout623.highLevelNext_mass_strict_mono
#print axioms Holdout623.highLevelNext_acyclic
#print axioms Holdout623.isCryptid_623
#print axioms Holdout623.isHalt_568_iff_623
#print axioms Holdout623.isDoesNotHalt_568_iff_623
#print axioms Holdout623.is_closed_pattern_set_568
#print axioms Holdout623.has_collatz_reduction_568
#print axioms Holdout623.isCryptid_568
#print axioms Holdout623.is_valid_highLevel_acceleration_568
#print axioms Holdout623.is_valid_even_acceleration_568
#print axioms Holdout623.evenNext_mass_strict_mono
#print axioms Holdout623.garden_of_eden_ten_halting_states
#print axioms Holdout623.no_halt_below_googol
#print axioms Holdout623.evenNext_reachesIn_mass_bound
#print axioms Holdout623.exact_backward_basin_le_100
#print axioms Holdout623.drainB_d_add
#print axioms Holdout623.drainB_eq_none_iff_zero
#print axioms Holdout623.drainB_shift_a
#print axioms Holdout623.evenNext_cascade_even_shift
#print axioms Holdout623.evenNext_cascade_odd_shift
#print axioms Holdout623.evenNext_turnaround_even_shift
#print axioms Holdout623.evenNext_turnaround_odd_shift
#print axioms Holdout623.RelatedCryptids.isCryptid_746
#print axioms Holdout623.RelatedCryptids.even_b_step_746
#print axioms Holdout623.RelatedCryptids.isHalt_746_iff_reaches_expTarget
#print axioms Holdout623.RelatedCryptids.isDoesNotHalt_746_iff_avoids_expTarget
#print axioms Holdout623.RelatedCryptids.isCryptid_644
#print axioms Holdout623.RelatedCryptids.odd_d_step_644
#print axioms Holdout623.RelatedCryptids.reload_safe_644
#print axioms Holdout623.RelatedCryptids.isHalt_644_iff_reaches_base4Target
#print axioms Holdout623.RelatedCryptids.isDoesNotHalt_644_iff_avoids_base4Target

-- Session 2: SingleLayer (11)
#print axioms Holdout623.drainBSingle_eq_drainB
#print axioms Holdout623.drainB_d_ge_three_mul
#print axioms Holdout623.drainB_a_lt_add_b
#print axioms Holdout623.theta_eq_two_roundsL_sub_deltaA
#print axioms Holdout623.drainB_eq_of_ge_minA
#print axioms Holdout623.minA_le_of_parity_pow3
#print axioms Holdout623.theta_and_roundsL_le_of_pow3
#print axioms Holdout623.psi_sharp_sandwich
#print axioms Holdout623.psi_extremal_low
#print axioms Holdout623.psi_extremal_high
#print axioms Holdout623.psi_injective_of_parity

-- Session 2: Underflow & Garden-of-Eden (11)
#print axioms Holdout623.drainB_zero_pow3_sub_one
#print axioms Holdout623.drainB_harmlessB
#print axioms Holdout623.drainB_zero_six_mul_recovery
#print axioms Holdout623.drainB_underflow_a_le
#print axioms Holdout623.drainBEven_post_underflow_safe
#print axioms Holdout623.evenNext_no_consecutive_underflows
#print axioms Holdout623.predecessor_of_halt1_no_underflow
#print axioms Holdout623.halt1_unique_predecessor_per_cone
#print axioms Holdout623.isDoesNotHalt_of_invariant_allowing_underflow
#print axioms Holdout623.unbounded_garden_of_eden_halting_states
#print axioms Holdout623.infinite_garden_of_eden_halting_sequence

-- Session 2: Era Return Map, Mass-Shear Coordinates & Ternary-Möbius vs Gauss (19)
#print axioms Holdout623.evenNext_even_cascade_mass_law
#print axioms Holdout623.evenNext_odd_cascade_mass_law
#print axioms Holdout623.evenNext_even_turnaround_mass_law
#print axioms Holdout623.evenNext_odd_turnaround_mass_law
#print axioms Holdout623.evenNext_cascade_projective_bound
#print axioms Holdout623.evenNext_turnaround_projective_bound
#print axioms Holdout623.evenNext_cascade_x_lt
#print axioms Holdout623.is_valid_era_acceleration
#print axioms Holdout623.isHalt_iff_era_acceleration
#print axioms Holdout623.isDoesNotHalt_iff_era_acceleration
#print axioms Holdout623.cascadeIter_shift_x
#print axioms Holdout623.eraNext_turnaround_parity_flip
#print axioms Holdout623.ternaryMobius_maps_unit_interval
#print axioms Holdout623.ternaryMobius_perron_frobenius_gauss
#print axioms Holdout623.ternaryMobius_preserves_gauss_ratio
#print axioms Holdout623.eraBoundary_strict_mono
#print axioms Holdout623.eraBranch_uniform_expansion
#print axioms Holdout623.eraCylinder_gaussRatio_excess
#print axioms Holdout623.eraCylinder_telescoping_limit_gap

-- Session 2: Valuation, Backward Cone Uniqueness & Universal 2D Modular Surjectivity (6)
#print axioms Holdout623.theta_mod_four_law
#print axioms Holdout623.predecessor_no_underflow_of_lt_cone
#print axioms Holdout623.evenNext_unique_predecessor_per_cone_of_lt
#print axioms Holdout623.psi_surjective_mod
#print axioms Holdout623.tauCas_surjective_mod
#print axioms Holdout623.evenNext_surjective_mod2D

-- Session 4: GrowthAndAutomata — Harmless-Underflow Trichotomy, 2-Era Growth & CTL Impossibility (15)
#print axioms Holdout623.drainB_zero_pow3_trichotomy
#print axioms Holdout623.eraNext_eq_some_of_harmless_underflow
#print axioms Holdout623.cascadeRun_eq_none_imp_pure_zero_underflow
#print axioms Holdout623.eraNext_eq_none_imp_noUnderflowAt
#print axioms Holdout623.garden_of_eden_zero_zero
#print axioms Holdout623.evenStart_unique_predecessor
#print axioms Holdout623.drainB_two_a_add_d_ge
#print axioms Holdout623.eraNext_turnaround_bounds
#print axioms Holdout623.eraNext_two_step_exponential_growth
#print axioms Holdout623.era_even_steps_exp_growth
#print axioms Holdout623.exists_halt_mod_pow3
#print axioms Holdout623.halt1_dense_mod2D
#print axioms Holdout623.orbit_reaches_large_both_of_nonhalt
#print axioms Holdout623.ctlCheck_target_eq_false
#print axioms Holdout623.ctlCheck_target568_eq_false

-- Session 6: RecoveryAndBackward — Pure Base-3 Sector, Exponential Underflow Strip & Safe Cascade Towers (15)
#print axioms Holdout623.highLevelNext_even_pure_base3
#print axioms Holdout623.two_deltaA_add_theta_eq
#print axioms Holdout623.evenNext_cascade_mass_eq
#print axioms Holdout623.evenNext_turnaround_mass_eq
#print axioms Holdout623.drainB_underflow_exp_bound
#print axioms Holdout623.evenNext_underflow_exp_bound
#print axioms Holdout623.predecessor_no_underflow_of_lt_pow3
#print axioms Holdout623.evenNext_unique_predecessor_per_cone_of_lt_pow3
#print axioms Holdout623.theta_le_add_four
#print axioms Holdout623.psi_le_four_mul_add_four
#print axioms Holdout623.minA_le_self
#print axioms Holdout623.deltaA_linear_bounds
#print axioms Holdout623.evenNextSteps_ne_none_of_safe
#print axioms Holdout623.cascade_safe_tower
#print axioms Holdout623.post_underflow_multi_step_safe_tower

-- Session 6B: EraFiber — Global tauCas Injectivity, Exact Parametric Era Halting Fibers & Era Garden-of-Eden Law (12)
#print axioms Holdout623.tauCas_ge_three_mul
#print axioms Holdout623.tauCas_injective
#print axioms Holdout623.tauCasIter_injective
#print axioms Holdout623.casBase2X_sub_deltaA_ge_minA
#print axioms Holdout623.casBase2X_strict_gap
#print axioms Holdout623.casBase2X_disjoint_lt
#print axioms Holdout623.cascadeRun_eq_none_iff_fiber
#print axioms Holdout623.eraFiberBase_disjoint_lt
#print axioms Holdout623.eraNext_eq_none_iff_fiber
#print axioms Holdout623.eraNext_d_eq_tauCasIter_of_lt_pow3
#print axioms Holdout623.isDoesNotHalt_target_iff_avoids_era_fibers
#print axioms Holdout623.isDoesNotHalt_568_iff_avoids_era_fibers

-- Phase 7A closed-form Era-Return Map & backward reconstruction theorems (12)
#print axioms Holdout623.turnInitD_mod_two
#print axioms Holdout623.turnInitD_injective
#print axioms Holdout623.casBase2X_succ_sub
#print axioms Holdout623.eraFiberBase_succ_sub
#print axioms Holdout623.eraFiberBase_mod_two
#print axioms Holdout623.eraFiberBase_partition
#print axioms Holdout623.cascadeRun_closed_form_zero
#print axioms Holdout623.cascadeRun_closed_form_succ
#print axioms Holdout623.eraNext_closed_form_zero
#print axioms Holdout623.eraNext_closed_form_succ
#print axioms Holdout623.eraNext_backward_reconstruction
#print axioms Holdout623.eraNext_unique_preimage_of_r

-- Phase 7B/7C: DiagonalizedEra — dTilde/turnGap Laws, Reset Parity, Two-Sided Separation & Base-3 Gauss PF (15)
#print axioms Holdout623.casOffset_add_two_eq_dTilde
#print axioms Holdout623.dTilde_tauCas
#print axioms Holdout623.dTilde_turnInitD
#print axioms Holdout623.isCascadeState_iff_euclidean
#print axioms Holdout623.isCascadeState_false_iff_turnGap_pos
#print axioms Holdout623.eraNext_zero_underflow_zero_turnGap
#print axioms Holdout623.eraNext_zero_underflow_succ_turnGap
#print axioms Holdout623.drainBResets_eq_zero_of_ge_minA
#print axioms Holdout623.drainB_parity_reset_law
#print axioms Holdout623.noUnderflowAt_turnaround_iff_turnGap
#print axioms Holdout623.isDoesNotHalt_of_two_sided_fiber_separation
#print axioms Holdout623.isDoesNotHalt_568_of_two_sided_fiber_separation
#print axioms Holdout623.base3GaussDenom_succ
#print axioms Holdout623.base3Gauss_perron_frobenius_term
#print axioms Holdout623.base3Gauss_perron_frobenius_sum

-- Phase 8A: BottcherAndTelescoping — Exact Telescoping, Rational Böttcher Conjugacy, Slope Semigroup & Affine Ray Obstruction (14)
#print axioms Holdout623.two_casBase2X_telescoped
#print axioms Holdout623.two_eraFiberBase_telescoped
#print axioms Holdout623.eraNext_zero_underflow_zero_mass_eq
#print axioms Holdout623.eraNext_zero_underflow_succ_mass_eq
#print axioms Holdout623.bottcherApprox_tauCas
#print axioms Holdout623.bottcherApprox_step_diff
#print axioms Holdout623.bottcherApprox_mono
#print axioms Holdout623.bottcherApprox_strict_mono_parity
#print axioms Holdout623.slopeMat_mod_three
#print axioms Holdout623.slopeMat_det_pow3
#print axioms Holdout623.slopeApply_sum_lt_pow3
#print axioms Holdout623.slopeApply_mass_ge
#print axioms Holdout623.slopeSemigroup_no_integer_eigenvalue
#print axioms Holdout623.no_affine_ray_closed_evenNext

-- Phase 8B/8C: DigitCountAndAffRLE — Exact {-1, +1, +3} Digit Counts, Finite-Union AffRLE & 2D Straddling Cone Obstructions (16)
#print axioms Holdout623.digits13_mem
#print axioms Holdout623.evalDigits13_digits13
#print axioms Holdout623.digits13_length
#print axioms Holdout623.theta_eq_digit_counts
#print axioms Holdout623.deltaA_eq_digit_counts
#print axioms Holdout623.roundsL_eq_digit_counts
#print axioms Holdout623.minA_le_pos1_add_neg1
#print axioms Holdout623.two_minA_le_theta
#print axioms Holdout623.digitLen13_pow3_sandwich
#print axioms Holdout623.minA_le_of_pow3
#print axioms Holdout623.slopeSemigroup_no_parallel_vector
#print axioms Holdout623.slopeApply_append
#print axioms Holdout623.slopeApply_scale
#print axioms Holdout623.validSlopeOrbit_scale
#print axioms Holdout623.no_finite_union_affine_rays_closed_evenNext
#print axioms Holdout623.affineCone_straddling_contains_unbounded_halt1
