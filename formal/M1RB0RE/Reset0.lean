import M1RB0RE.Hub

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem chainL_B_01_r0 (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem chainR_C_10_r0 (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem reset0_raw (x : ℕ) (l : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) {{A}}> default) [target]⊢⁺
      ((((l <+ ([1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ x)) <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) {{A}}> default) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ x)) <{{B}} (([1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h1 := chainL_B_01_r0 x (l <+ ([0] : List (Fin 2))) (([1] : List (Fin 2)) +> default)
  have h2 : ((l <+ ([0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ x) +> (([1] : List (Fin 2)) +> default))) [target]⊢⁺ ((l <+ ([1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ x) +> (([1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h3 := chainR_C_10_r0 x (l <+ ([1] : List (Fin 2))) (([1] : List (Fin 2)) +> default)
  have h4 : (((l <+ ([1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ x)) {{C}}> (([1] : List (Fin 2)) +> default)) [target]⊢⁺ ((((l <+ ([1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ x)) <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default) := by
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem decomp_ones (l : ListBlank (Fin 2)) :
    ∃ (l' : ListBlank (Fin 2)) (j : ℕ), l = (l' <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ j) := by
  induction l using ListBlank.induction_on with
  | _ L =>
    induction L with
    | nil =>
      refine ⟨default, 0, ?_⟩
      simp only [list_pow_zero, ListBlank.append_nil]
      exact (ListBlank.cons_zero_default).symm
    | cons a L ih =>
      obtain ⟨l', j, hj⟩ := ih
      have hmk : (ListBlank.mk (a :: L) : ListBlank (Fin 2)) = ListBlank.mk L <+ [a] := rfl
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · exact ⟨ListBlank.mk L, 0, by rw [hmk]; simp⟩
      · refine ⟨l', j + 1, ?_⟩
        rw [hmk, hj, ListBlank.append_append, list_pow_succ]

theorem ones_pair_pow (x : ℕ) : (([1, 1] : List (Fin 2)) ^ x) = (([1] : List (Fin 2)) ^ (2 * x)) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [list_pow_succ, ih, show 2 * (x + 1) = 2 * x + 1 + 1 by omega, list_pow_succ, list_pow_succ]
    rfl

theorem ones_pow_add (a b : ℕ) :
    (([1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b) = ([1] : List (Fin 2)) ^ (a + b) := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih => rw [list_pow_succ, List.append_assoc, ih, show a + 1 + b = (a + b) + 1 by omega, list_pow_succ]

theorem reset0 (x j : ℕ) (l : ListBlank (Fin 2)) :
    (hub x 0 ((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ j))) [target]⊢⁺
      (hub 1 (2 * x + 3 + j) l) := by
  have h := reset0_raw x ((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ j))
  have e1 : hub x 0 ((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ j)) =
      (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ j)) <+ ([0] : List (Fin 2))) <+
        (([1, 0] : List (Fin 2)) ^ x)) {{A}}> default) := by
    unfold hub
    rw [list_pow_zero]
    rfl
  have elist : ([1, 0] : List (Fin 2)) ^ 1 ++ ([1] : List (Fin 2)) ^ (2 * x + 3 + j) =
      ([1, 0, 1, 1] : List (Fin 2)) ++ ((([1, 1] : List (Fin 2)) ^ x) ++ (([1] : List (Fin 2)) ++ (([1] : List (Fin 2)) ^ j))) := by
    rw [ones_pair_pow, list_pow_one, show 2 * x + 3 + j = 2 + (2 * x + (1 + j)) by omega, list_pow_add,
      list_pow_add, list_pow_add, list_pow_one]
    simp [list_pow_succ]
  have e2 : hub 1 (2 * x + 3 + j) l =
      (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ j)) <+ ([1] : List (Fin 2))) <+
        (([1, 1] : List (Fin 2)) ^ x)) <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default := by
    unfold hub
    simp only [ListBlank.append_append]
    rw [← List.append_assoc, elist]
    simp only [List.append_assoc]
  rw [e1, e2]
  exact h

end M1RB0RE
