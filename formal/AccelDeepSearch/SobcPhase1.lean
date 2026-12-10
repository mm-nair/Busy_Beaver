import AccelDeepSearch.SobcEra

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

def dval : List ℕ → ℕ
  | [] => 0
  | d :: t => d + 8 * dval t

def Valid (rds : List ℕ) : Prop := ∀ d ∈ rds, d < 8

theorem dval_rep0 (z : ℕ) (t : List ℕ) : dval (List.replicate z 0 ++ t) = 8 ^ z * dval t := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append, dval, ih, pow_succ]
    ring

theorem dval_rep7 (z : ℕ) (t : List ℕ) :
    dval (List.replicate z 7 ++ t) + 1 = 8 ^ z * (dval t + 1) := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append, dval, pow_succ]
    have : 7 + 8 * dval (List.replicate z 7 ++ t) + 1 = 8 * (dval (List.replicate z 7 ++ t) + 1) := by
      ring
    rw [this, ih]
    ring

theorem eq_rep_zero_of_dval (rds : List ℕ) (h : dval rds = 0) :
    rds = List.replicate rds.length 0 := by
  induction rds with
  | nil => rfl
  | cons d t ih =>
    simp only [dval] at h
    have hd : d = 0 := by omega
    have ht : dval t = 0 := by omega
    rw [List.length_cons, List.replicate_succ, hd, ← ih ht]

theorem decomp (rds : List ℕ) (hv : Valid rds) (h : dval rds ≠ 0) :
    ∃ z u rest, rds = List.replicate z 0 ++ (u + 1) :: rest ∧ u + 1 < 8 ∧ Valid rest := by
  induction rds with
  | nil => simp [dval] at h
  | cons d t ih =>
    have hvt : Valid t := fun x hx => hv x (List.mem_cons_of_mem d hx)
    have hd8 : d < 8 := hv d List.mem_cons_self
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht : dval t ≠ 0 := by simp only [dval] at h; omega
      obtain ⟨z, u, rest, he, hu, hr⟩ := ih hvt ht
      exact ⟨z + 1, u, rest, by rw [he, List.replicate_succ, List.cons_append], hu, hr⟩
    · exact ⟨0, d - 1, t, by simp; omega, by omega, hvt⟩

theorem tick_general (l : ListBlank (Fin 2)) (rds : List ℕ) (low k : ℕ) (hv : Valid rds)
    (hl : low < 4) (hne : low + 4 * dval rds ≠ 0) :
    ∃ rds' low', Valid rds' ∧ low' < 4 ∧ rds'.length = rds.length ∧
      low' + 4 * dval rds' + 1 = low + 4 * dval rds ∧
      (cfg l rds low k) [target]⊢⁺ (cfg l rds' low' (k + 2)) := by
  match low, hl with
  | 1, _ => exact ⟨rds, 0, hv, by omega, rfl, by omega, tick_low_1 l rds k⟩
  | 2, _ => exact ⟨rds, 1, hv, by omega, rfl, by omega, tick_low_2 l rds k⟩
  | 3, _ => exact ⟨rds, 2, hv, by omega, rfl, by omega, tick_low_3 l rds k⟩
  | 0, _ =>
    have hd : dval rds ≠ 0 := by omega
    obtain ⟨z, u, rest, he, hu, hr⟩ := decomp rds hv hd
    subst he
    have hval : 3 + 4 * dval (List.replicate z 7 ++ u :: rest) + 1 =
        0 + 4 * dval (List.replicate z 0 ++ (u + 1) :: rest) := by
      have h7 := dval_rep7 z (u :: rest)
      rw [dval_rep0]
      simp only [dval] at h7 ⊢
      have : 3 + 4 * dval (List.replicate z 7 ++ u :: rest) + 1 =
          4 * (dval (List.replicate z 7 ++ u :: rest) + 1) := by ring
      rw [this, h7]
      ring
    have hvalid : Valid (List.replicate z 7 ++ u :: rest) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; omega
      · rcases List.mem_cons.mp hx with hx | hx
        · omega
        · exact hr x hx
    have hlen : (List.replicate z 7 ++ u :: rest).length = (List.replicate z 0 ++ (u + 1) :: rest).length := by
      simp
    refine ⟨List.replicate z 7 ++ u :: rest, 3, hvalid, by omega, hlen, hval, ?_⟩
    match u, hu with
    | 0, _ => exact tick_borrow_1 l rest z k
    | 1, _ => exact tick_borrow_2 l rest z k
    | 2, _ => exact tick_borrow_3 l rest z k
    | 3, _ => exact tick_borrow_4 l rest z k
    | 4, _ => exact tick_borrow_5 l rest z k
    | 5, _ => exact tick_borrow_6 l rest z k
    | 6, _ => exact tick_borrow_7 l rest z k

theorem era_run (V : ℕ) : ∀ (l : ListBlank (Fin 2)) (rds : List ℕ) (low k : ℕ), Valid rds → low < 4 →
    low + 4 * dval rds = V →
    (cfg l rds low k) [target]⊢* (cfg l (List.replicate rds.length 0) 0 (k + 2 * V)) := by
  induction V with
  | zero =>
    intro l rds low k _ _ hV
    have hlow : low = 0 := by omega
    have hd : dval rds = 0 := by omega
    rw [hlow, ← eq_rep_zero_of_dval rds hd]
    exact ReachesStar.refl _ _
  | succ V ih =>
    intro l rds low k hv hl hV
    obtain ⟨rds', low', hv', hl', hlen, hval, hstep⟩ := tick_general l rds low k hv hl (by omega)
    have h2 := ih l rds' low' (k + 2) hv' hl' (by omega)
    rw [hlen, show k + 2 + 2 * V = k + 2 * (V + 1) by ring] at h2
    exact hstep.to_star.trans h2

theorem valid_rep7 (u : ℕ) : Valid (List.replicate u 7) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  omega

theorem cycle (l : ListBlank (Fin 2)) (u k : ℕ) :
    (cfg (l <+ (fuelR ++ fuelR)) (List.replicate u 7) 3 k) [target]⊢*
      (cfg l (List.replicate (u + 1) 7) 3 (k + 8 ^ (u + 1))) := by
  have hmax : 3 + 4 * dval (List.replicate u 7) = 4 * 8 ^ u - 1 := by
    have h := dval_rep7 u []
    simp only [List.append_nil, dval] at h
    have hp : 1 ≤ 8 ^ u := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h1 := era_run (4 * 8 ^ u - 1) (l <+ (fuelR ++ fuelR)) (List.replicate u 7) 3 k (valid_rep7 u)
    (by norm_num) hmax
  rw [List.length_replicate] at h1
  have h2 := event_step l u (k + 2 * (4 * 8 ^ u - 1))
  have hk : k + 2 * (4 * 8 ^ u - 1) + 2 = k + 8 ^ (u + 1) := by
    have hp : 1 ≤ 8 ^ u := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  rw [hk] at h2
  exact h1.trans h2.to_star

def wallGain (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 8 ^ (u + 1) + wallGain (u + 1) j

theorem fuel_pow_split (l : ListBlank (Fin 2)) (n : ℕ) :
    (l <+ fuelR ^ (n + 2)) = ((l <+ fuelR ^ n) <+ (fuelR ++ fuelR)) := by
  rw [list_pow_succ, list_pow_succ, ← List.append_assoc, split_left]

theorem run_fuel (j : ℕ) : ∀ (l : ListBlank (Fin 2)) (u k : ℕ),
    (cfg (l <+ fuelR ^ (2 * j)) (List.replicate u 7) 3 k) [target]⊢*
      (cfg l (List.replicate (u + j) 7) 3 (k + wallGain u j)) := by
  induction j with
  | zero =>
    intro l u k
    have : (l <+ fuelR ^ (2 * 0)) = l := rfl
    rw [this, Nat.add_zero, wallGain, Nat.add_zero]
  | succ j ih =>
    intro l u k
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, fuel_pow_split]
    have h1 := cycle (l <+ fuelR ^ (2 * j)) u k
    have h2 := ih l (u + 1) (k + 8 ^ (u + 1))
    rw [show u + 1 + j = u + (j + 1) by ring, Nat.add_assoc] at h2
    exact h1.trans h2

end AccelDeepSearch.Sobc
