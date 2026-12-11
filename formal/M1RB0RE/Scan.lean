import M1RB0RE.Reset0

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem left_head_eq (q : Fin 6) (a : Fin 2) (l R : ListBlank (Fin 2)) :
    ((ListBlank.cons a l) <{{q}} R) = (l {{q}}> (ListBlank.cons a R)) := by
  simp [ListBlank.head_cons, ListBlank.tail_cons]

theorem chainL_A_10_sc (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([0, 1] : List (Fin 2)) ^ k)) <{{A}} r) [target]⊢* (l <{{A}} ((([0, 1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ (([0, 1] : List (Fin 2)) ^ (k + 1))) <{{A}} r) [target]⊢⁺
        ((l <+ (([0, 1] : List (Fin 2)) ^ k)) <{{A}} (([0, 1] : List (Fin 2)) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l (([0, 1] : List (Fin 2)) +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem scanL_step (m : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([1] : List (Fin 2))) <+ (([0, 1] : List (Fin 2)) ^ (m + 3))) {{A}}> (([1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (k + 2)) +> r))) [target]⊢⁺
      ((l <+ ([1] : List (Fin 2))) <{{A}} ((([0, 1] : List (Fin 2)) ^ (m + 2)) +> (([0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (k + 0)) +> r)))) := by
  have h0 : (((l <+ ([1] : List (Fin 2))) <+ (([0, 1] : List (Fin 2)) ^ (m + 3))) {{A}}> (([1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (k + 2)) +> r))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ (([0, 1] : List (Fin 2)) ^ (m + 2))) <{{A}} (([0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (k + 0)) +> r))) := by
    rw [ListBlank.append_pow_succ]
    rw [ListBlank.append_pow_succ]
    rw [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_A_10_sc (m + 2) (l <+ ([1] : List (Fin 2))) (([0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (k + 0)) +> r))
  exact (h0.trans_star h1)

end M1RB0RE
