import AccelDeepSearch.SobcTick

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

theorem evchainL_A_010111 (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) <{{A}} r) [target]⊢* (l <{{A}} ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (k + 1))) <{{A}} r) [target]⊢⁺
        ((l <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) <{{A}} (([1, 1, 1, 0, 1, 0] : List (Fin 2)) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l (([1, 1, 1, 0, 1, 0] : List (Fin 2)) +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem evchainL_D_011101 (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k)) <{{D}} r) [target]⊢* (l <{{D}} ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ (k + 1))) <{{D}} r) [target]⊢⁺
        ((l <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k)) <{{D}} (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem evchainL_E_101110111111 (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ k)) <{{E}} r) [target]⊢* (l <{{E}} ((([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ (k + 1))) <{{E}} r) [target]⊢⁺
        ((l <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ k)) <{{E}} (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem evchainL_F_110101 (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k)) <{{F}} r) [target]⊢* (l <{{F}} ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (k + 1))) <{{F}} r) [target]⊢⁺
        ((l <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k)) <{{F}} (([1, 0, 1, 1, 1, 0] : List (Fin 2)) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l (([1, 0, 1, 1, 1, 0] : List (Fin 2)) +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem evchainR_A_011100010111 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{A}}> ((([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> r)) [target]⊢* ((l <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k)) {{A}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : (l {{A}}> ((([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> r)) [target]⊢⁺
        ((([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) +> l) {{A}}> ((([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) +> l) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem evchainR_B_101011 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{B}}> ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> r)) [target]⊢* ((l <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) {{B}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : (l {{B}}> ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (k + 1)) +> r)) [target]⊢⁺
        ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) +> l) {{B}}> ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (([1, 1, 1, 0, 1, 0] : List (Fin 2)) +> l) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem evchainR_B_101110 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{B}}> ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> r)) [target]⊢* ((l <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k)) {{B}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : (l {{B}}> ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ (k + 1)) +> r)) [target]⊢⁺
        ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) +> l) {{B}}> ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (([1, 0, 1, 1, 1, 0] : List (Fin 2)) +> l) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

theorem evchainR_B_111010 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{B}}> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> r)) [target]⊢* ((l <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k)) {{B}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : (l {{B}}> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (k + 1)) +> r)) [target]⊢⁺
        ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> l) {{B}}> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> l) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

set_option maxHeartbeats 4000000 in
theorem event_fuel_raw (z : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) :
    (((((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) {{B}}> default) [target]⊢⁺
      (((((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) <+ ([1, 1, 1, 0, 1, 0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0] : List (Fin 2))) {{B}}> default) := by
  have h0 : (((((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) {{B}}> default) [target]⊢⁺ (((((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) <{{A}} (([1, 1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h1 := evchainL_A_010111 k (((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2))) (([1, 1] : List (Fin 2)) +> default)
  have h2 : ((((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2))) <{{A}} ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default))) [target]⊢⁺ (((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ z)) <{{E}} (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] : List (Fin 2)) +> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default)))) := by
    bb_steps
  have h3 := evchainL_E_101110111111 z (l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] : List (Fin 2)) +> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default)))
  have h4 : ((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <{{E}} ((([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ z) +> (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] : List (Fin 2)) +> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default))))) [target]⊢⁺ ((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) {{A}}> ((([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ z) +> (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] : List (Fin 2)) +> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default))))) := by
    bb_steps
  have h5 := evchainR_A_011100010111 z (l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] : List (Fin 2)) +> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default)))
  have h6 : (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) {{A}}> (([0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] : List (Fin 2)) +> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default)))) [target]⊢⁺ ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h7 := evchainR_B_111010 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 1] : List (Fin 2)) +> default)
  have h8 : (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k)) {{B}}> (([1, 1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k)) <{{F}} (([1, 0, 1, 1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h9 := evchainL_F_110101 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 1] : List (Fin 2)) +> default)
  have h10 : ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <{{F}} ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> (([1, 0, 1, 1] : List (Fin 2)) +> default))) [target]⊢⁺ ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> (([1, 0, 1, 1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h11 := evchainR_B_101110 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 1] : List (Fin 2)) +> default)
  have h12 : (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k)) {{B}}> (([1, 0, 1, 1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k)) <{{D}} (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h13 := evchainL_D_011101 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h14 : ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <{{D}} ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) [target]⊢⁺ ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h15 := evchainR_B_101011 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h16 : (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) {{B}}> (([1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) <{{A}} (([1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h17 := evchainL_A_010111 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h18 : ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2))) <{{A}} ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) [target]⊢⁺ ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h19 := evchainR_B_111010 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h20 : (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k)) {{B}}> (([1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k)) <{{F}} (([1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h21 := evchainL_F_110101 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h22 : ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <{{F}} ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> (([1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) [target]⊢⁺ ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> ((([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> (([1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h23 := evchainR_B_101110 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h24 : (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k)) {{B}}> (([1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 0] : List (Fin 2)) ^ k)) <{{D}} (([1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) := by
    bb_steps
  have h25 := evchainL_D_011101 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h26 : ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <{{D}} ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> (([1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) [target]⊢⁺ ((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) {{B}}> ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> (([1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) := by
    bb_steps
  have h27 := evchainR_B_101011 k (((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) (([1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)
  have h28 : (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) {{B}}> (([1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)) [target]⊢⁺ (((((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) <+ ([1, 1, 1, 0, 1, 0] : List (Fin 2))) <+ ([1, 1, 1, 0, 1, 0] : List (Fin 2))) {{B}}> default) := by
    bb_steps
  exact ((((((((((((((((((((((((((((h0.trans_star h1).trans h2).trans_star h3).trans h4).trans_star h5).trans h6).trans_star h7).trans h8).trans_star h9).trans h10).trans_star h11).trans h12).trans_star h13).trans h14).trans_star h15).trans h16).trans_star h17).trans h18).trans_star h19).trans h20).trans_star h21).trans h22).trans_star h23).trans h24).trans_star h25).trans h26).trans_star h27).trans h28)

set_option maxHeartbeats 4000000 in
theorem event_fuel (z : ℕ) (k : ℕ) (l : ListBlank (Fin 2)) :
    (((((l <+ ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) {{B}}> default) [target]⊢⁺
      (((((l <+ ([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] : List (Fin 2))) <+ (([0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ z)) <+ ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List (Fin 2))) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (k + 1 + 1))) {{B}}> default) := by
  have h := event_fuel_raw z k l
  rw [ListBlank.append_pow_succ, ListBlank.append_pow_succ]
  exact h

end AccelDeepSearch.Sobc
