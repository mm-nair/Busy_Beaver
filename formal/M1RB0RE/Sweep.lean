import BusyBeaver.Basic
import BusyBeaver.Bridge

namespace M1RB0RE

open BusyBeaver SixState Turing

def mirrorMachine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1LB0LE_1RC0LA_0RD1RB_1RA1RE_0RB0RF_1RD---"

abbrev target : Machine (Fin 2) (Fin 6) :=
  mirrorMachine.toBB

theorem chainL_B_01 (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1, 0] : List (Fin 2)) ^ k)) <{{B}} r) [target]⊢* (l <{{B}} ((([1, 0] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ (([1, 0] : List (Fin 2)) ^ (k + 1))) <{{B}} r) [target]⊢⁺
        ((l <+ (([1, 0] : List (Fin 2)) ^ k)) <{{B}} (([1, 0] : List (Fin 2)) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l (([1, 0] : List (Fin 2)) +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem carryR_A_1_10 (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ k) +> r)) [target]⊢* (((l <+ (([1, 0] : List (Fin 2)) ^ k)) <+ ([1] : List (Fin 2))) {{A}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> r)) [target]⊢⁺
        (((l <+ ([1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (l <+ ([1, 0] : List (Fin 2))) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem sweep_raw (x : ℕ) (y : ℕ) (l : ListBlank (Fin 2)) :
    (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 1, 1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) {{A}}> default) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) <+ ([1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{A}}> default) := by
  have h0 : (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 1, 1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) {{A}}> default) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 1, 1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) <{{B}} (([1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h1 := chainL_B_01 x (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 1, 1] : List (Fin 2))) (([1] : List (Fin 2)) +> default)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 1, 1] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ x) +> (([1] : List (Fin 2)) +> default))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ x) +> (([1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h3 := carryR_A_1_10 x (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 0] : List (Fin 2))) (([1] : List (Fin 2)) +> default)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) <+ ([1] : List (Fin 2))) {{A}}> (([1] : List (Fin 2)) +> default)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) <+ ([1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{A}}> default) := by
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

end M1RB0RE
