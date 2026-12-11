import M1RB0RE.Stack

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem chainR_C_10_rs (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem rstep_raw_cg_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (l {{C}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{D}}> r) := by
  have h0 : (l {{C}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{D}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem rstep_raw_cg_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (l {{C}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{B}}> r) := by
  have h0 : (l {{C}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{B}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem rstep_raw_cg_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (l {{C}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 0))) {{C}}> r) := by
  have h0 : (l {{C}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 0)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_rs (k + 0) (l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem rstep_raw_cd_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((l <+ ([1, 0, 1, 0] : List (Fin 2))) {{D}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{D}}> r) := by
  have h0 : ((l <+ ([1, 0, 1, 0] : List (Fin 2))) {{D}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{D}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem rstep_raw_cd_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((l <+ ([1, 0, 1, 0] : List (Fin 2))) {{D}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{B}}> r) := by
  have h0 : ((l <+ ([1, 0, 1, 0] : List (Fin 2))) {{D}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{B}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem rstep_raw_cd_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((l <+ ([1, 0, 1, 0] : List (Fin 2))) {{D}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 0))) {{C}}> r) := by
  have h0 : ((l <+ ([1, 0, 1, 0] : List (Fin 2))) {{D}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 0)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_rs (k + 0) (l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem rstep_raw_cb_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((l <+ ([0, 1, 1, 0] : List (Fin 2))) {{B}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{D}}> r) := by
  have h0 : ((l <+ ([0, 1, 1, 0] : List (Fin 2))) {{B}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{D}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem rstep_raw_cb_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((l <+ ([0, 1, 1, 0] : List (Fin 2))) {{B}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{B}}> r) := by
  have h0 : ((l <+ ([0, 1, 1, 0] : List (Fin 2))) {{B}}> (([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{B}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem rstep_raw_cb_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((l <+ ([0, 1, 1, 0] : List (Fin 2))) {{B}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 0))) {{C}}> r) := by
  have h0 : ((l <+ ([0, 1, 1, 0] : List (Fin 2))) {{B}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 0)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_rs (k + 0) (l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (h0.trans_star h1)

end M1RB0RE
