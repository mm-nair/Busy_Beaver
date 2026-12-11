import M1RB0RE.StackRun

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem chainR_C_10_tn (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem chainL_B_01_tn (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem carryR_A_1_10_tn (k : ℕ) (l r : ListBlank (Fin 2)) :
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

theorem turn_raw_0_0_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (l {{B}}> (([0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2))) {{D}}> r) := by
  have h0 : (l {{B}}> (([0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2))) {{D}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_0_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (l {{B}}> (([0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2))) {{B}}> r) := by
  have h0 : (l {{B}}> (([0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((l <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2))) {{B}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_0_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (l {{B}}> (([0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 0))) {{C}}> r) := by
  have h0 : (l {{B}}> (([0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 0)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 0) (l <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_0_3_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_3_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_3_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 2) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_0_4_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_4_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_4_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 2) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_0_5_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_5_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_0_5_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 2) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_0_g_3 (j : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (j + 5))) {{C}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
  have h0 : (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (j + 5) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (j + 5)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (j + 5)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := chainR_C_10_tn (j + 5) ((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  exact (((h0.trans_star h1).trans h2).trans_star h3)

theorem turn_raw_0_g_4 (j : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (j + 5))) {{C}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
  have h0 : (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (j + 5) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (j + 5)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (j + 5)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := chainR_C_10_tn (j + 5) ((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  exact (((h0.trans_star h1).trans h2).trans_star h3)

theorem turn_raw_0_g_g (j : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      ((((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (j + 5))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 0))) {{C}}> r) := by
  have h0 : (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (j + 5))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (j + 5) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h2 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (j + 5)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (j + 5)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := chainR_C_10_tn (j + 5) ((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h4 : ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (j + 5))) {{C}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (j + 5))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 0)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h5 := chainR_C_10_tn (k + 0) ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (j + 5))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) r
  exact (((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5)

theorem turn_raw_1_0_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{D}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{D}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_0_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      (((l <+ ([1] : List (Fin 2))) <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_0_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((l <+ ([0] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      ((((l <+ ([1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 0))) {{C}}> r) := by
  have h0 : (((l <+ ([0] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 0)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 0) ((l <+ ([1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_1_3_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_3_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_3_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 2) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_1_4_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_4_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_4_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 2) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_1_5_3  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_5_4  (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_5_g (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 2) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_1_g_3 (j : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_g_4 (j : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

theorem turn_raw_1_g_g (j : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainR_C_10_tn (k + 2) (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (h0.trans_star h1)

theorem turn_raw_g_0_3 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (m + 1))) {{C}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
  have h0 : (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := chainR_C_10_tn (m + 1) ((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  exact (((h0.trans_star h1).trans h2).trans_star h3)

theorem turn_raw_g_0_4 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (m + 1))) {{C}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
  have h0 : (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := chainR_C_10_tn (m + 1) ((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  exact (((h0.trans_star h1).trans h2).trans_star h3)

theorem turn_raw_g_0_g (m : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      ((((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 0))) {{C}}> r) := by
  have h0 : (((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) ((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h2 : (((l <+ ([0] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) [target]⊢⁺ (((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := chainR_C_10_tn (m + 1) ((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h4 : ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (m + 1))) {{C}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 0)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h5 := chainR_C_10_tn (k + 0) ((((l <+ ([1] : List (Fin 2))) <+ ([1, 1] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) r
  exact (((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5)

theorem turn_raw_g_3_3 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_3_4 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_3_g (m : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h5 := chainR_C_10_tn (k + 2) (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5)

theorem turn_raw_g_4_3 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_4_4 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_4_g (m : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h5 := chainR_C_10_tn (k + 2) (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5)

theorem turn_raw_g_5_3 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_5_4 (m : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_5_g (m : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ ([1, 1, 1, 1, 1] : List (Fin 2))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h5 := chainR_C_10_tn (k + 2) (((((l <+ ([0] : List (Fin 2))) <+ ([0, 1, 0, 1, 1] : List (Fin 2))) <+ ([1] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5)

theorem turn_raw_g_g_3 (m : ℕ) (j : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_g_4 (m : ℕ) (j : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺
      ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) +> r)) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> r) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact ((((h0.trans_star h1).trans h2).trans_star h3).trans h4)

theorem turn_raw_g_g_g (m : ℕ) (j : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) (r : ListBlank (Fin 2)) :
    ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺
      (((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) <+ (([1, 1] : List (Fin 2)) ^ (k + 2))) {{C}}> r) := by
  have h0 : ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([0] : List (Fin 2))) {{B}}> (([1, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <{{B}} (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h1 := chainL_B_01_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h2 : ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 6))) <+ ([1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) [target]⊢⁺ (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ ([1] : List (Fin 2))) {{A}}> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r)))) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h3 := carryR_A_1_10_tn (m + 1) (((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))
  have h4 : ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1] : List (Fin 2))) {{A}}> (([1, 0, 1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (k + 5)) +> r))) [target]⊢⁺ ((((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ (k + 2)) +> r)) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  have h5 := chainR_C_10_tn (k + 2) (((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (j + 3))) <+ ([1, 0, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 1))) <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2))) r
  exact (((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5)

end M1RB0RE
