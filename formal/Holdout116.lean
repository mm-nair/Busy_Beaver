import Holdout116.Chain
import Holdout116.SecondStack
import Holdout116.HaltSet
import Holdout116.Micro
import Holdout116.Parity

/-!
# BB(6) Holdout #116 (`1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`)

Root import and transitive-check manifest for `Holdout116`.
-/

#print axioms Holdout116.evalM_peel
#print axioms Holdout116.evalM_bulk
#print axioms Holdout116.c0_double
#print axioms Holdout116.c0_halt_edge
#print axioms Holdout116.c0_chain
#print axioms Holdout116.c0_zero_shift
#print axioms Holdout116.chain_halts
#print axioms Holdout116.chainA_closed
#print axioms Holdout116.chainSum_closed
#print axioms Holdout116.halts_from_chain_start
#print axioms Holdout116.c0_end_eq
#print axioms Holdout116.c0_end_m1
#print axioms Holdout116.c0_end_m2
#print axioms Holdout116.c0_end_m3
#print axioms Holdout116.reachable_good
#print axioms Holdout116.c1_never_halts
#print axioms Holdout116.halt_only_at_c0
#print axioms Holdout116.collatzHalts_iff_reach_none
#print axioms Holdout116.isHalt_iff_reach_c0_halt
#print axioms Holdout116.evalR_false_none
#print axioms Holdout116.evalS_false_none
#print axioms Holdout116.evalM_false_none
#print axioms Holdout116.c0_halt_iff
#print axioms Holdout116.isHalt_iff_reach_halt_pair
#print axioms Holdout116.c0_reflect
#print axioms Holdout116.c1_reflect
#print axioms Holdout116.c0_push
#print axioms Holdout116.c1_pop
#print axioms Holdout116.evalM_oddLow_false_odd
#print axioms Holdout116.evalM_oddLow_true
#print axioms Holdout116.evalM_c0_odd_even
#print axioms Holdout116.c1_oddLow
#print axioms Holdout116.c0_odd_pred
#print axioms Holdout116.odd_c0_origin
#print axioms Holdout116.isHalt_iff_odd_chain_start
