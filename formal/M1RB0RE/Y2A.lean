import M1RB0RE.Norm

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem chainL_B_01_y2A (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem carryR_A_1_10_y2A (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem chainR_C_10_y2A (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{C}}> ((([1, 0] : List (Fin 2)) ^ k) +> r)) [target]⊢* ((l <+ (([1, 1] : List (Fin 2)) ^ k)) {{C}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : (l {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> r)) [target]⊢⁺
        ((([1, 1] : List (Fin 2)) +> l) {{C}}> ((([1, 0] : List (Fin 2)) ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (([1, 1] : List (Fin 2)) +> l) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem y2_A_raw (a : ℕ) (b : ℕ) (x : ℕ) :
    ((((((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (x + 8))) {{A}}> default) [target]⊢⁺
      (((((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (x + 3))) <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default) := by
  have h0 : ((((((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (x + 8))) {{A}}> default) [target]⊢⁺ ((((((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (x + 8))) <{{B}} (([1] : List (Fin 2)) +> default)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_y2A (x + 8) ((((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 1, 0] : List (Fin 2))) (([1] : List (Fin 2)) +> default)
  have h2 : (((((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (x + 8)) +> (([1] : List (Fin 2)) +> default))) [target]⊢⁺ ((((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <{{B}} (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (x + 6)) +> (([1] : List (Fin 2)) +> default)))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := chainL_B_01_y2A (a + 8) ((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (x + 6)) +> (([1] : List (Fin 2)) +> default)))
  have h4 : (((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (a + 8)) +> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (x + 6)) +> (([1] : List (Fin 2)) +> default))))) [target]⊢⁺ ((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (a + 8)) +> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (x + 6)) +> (([1] : List (Fin 2)) +> default))))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h5 := carryR_A_1_10_y2A (a + 8) ((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (x + 6)) +> (([1] : List (Fin 2)) +> default)))
  have h6 : (((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (x + 6)) +> (([1] : List (Fin 2)) +> default)))) [target]⊢⁺ (((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (x + 3)) +> (([1] : List (Fin 2)) +> default))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h7 := chainR_C_10_y2A (x + 3) ((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) (([1] : List (Fin 2)) +> default)
  have h8 : ((((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (x + 3))) {{C}}> (([1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (x + 3))) <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5).trans h6).trans_star h7).trans h8)

def shapeA (a b : ℕ) : ListBlank (Fin 2) :=
  ((default : ListBlank (Fin 2)) <+ (([1] : List (Fin 2)) ^ b)) <+ (([1, 0] : List (Fin 2)) ^ a)

theorem y2_A (a b x : ℕ) :
    (hub (x + 8) 2 (shapeA (a + 8) (b + 7))) [target]⊢⁺ (hub 1 (2 * x + 9) (shapeA (a + 15) (b + 4))) := by
  have h := y2_A_raw a b x
  have e1 : hub (x + 8) 2 (shapeA (a + 8) (b + 7)) =
      ((((((default <+ (([1] : List (Fin 2)) ^ (b + 6))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (x + 8))) {{A}}> default) := by
    unfold shapeA; tape_norm
  have e2 : hub 1 (2 * x + 9) (shapeA (a + 15) (b + 4)) =
      (((((((default <+ (([1] : List (Fin 2)) ^ (b + 4))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (a + 8))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (x + 3))) <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default) := by
    unfold shapeA; tape_norm
  rw [e1, e2]; exact h

end M1RB0RE
