import AccelDeepSearch.SobcConv

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

theorem c2chainR_B_110101 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{B}}> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> r)) [target]⊢* ((l <+ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k)) {{B}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : (l {{B}}> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ (k + 1)) +> r)) [target]⊢⁺
        ((([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) {{B}}> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem conv_part2_raw (k : ℕ) (l : ListBlank (Fin 2)) :
    ((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{C}}> (([1] : List (Fin 2)) +> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ (k + 2)) +> (([1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)))) [target]⊢⁺
      (((((l <+ ([0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 0))) <+ ([1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] : List (Fin 2))) {{B}}> default) := by
  have h0 : ((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{C}}> (([1] : List (Fin 2)) +> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ (k + 2)) +> (([1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)))) [target]⊢⁺ (((l <+ ([0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{B}}> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ (k + 2)) +> (([1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h1 := c2chainR_B_110101 (k + 2) ((l <+ ([0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h2 : ((((l <+ ([0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((l <+ ([0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 0))) <+ ([1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] : List (Fin 2))) {{B}}> default) := by
    rw [ListBlank.append_pow_succ]
    rw [ListBlank.append_pow_succ]
    bb_steps
  exact ((h0.trans_star h1).trans h2)

end AccelDeepSearch.Sobc
