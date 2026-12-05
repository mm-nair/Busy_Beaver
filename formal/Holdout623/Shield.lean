import Holdout623.Parity

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-! ## Exact 3-adic Halting Criterion and Sharp `drainB` Non-Halting Shield -/

/-- **Theorem (`THM-EVALA-HALT-IFF`)**:
`evalA a k m = none` if and only if `2 * k + 1 = 3 ^ a * (6 * q + 1)` for some `q : ℕ`
(equivalently `k = (3 ^ a - 1) / 2 + 3 ^ (a + 1) * q`). -/
theorem evalA_eq_none_iff (a : ℕ) : ∀ (k m : ℕ),
    evalA a k m = none ↔ ∃ q : ℕ, 2 * k + 1 = 3 ^ a * (6 * q + 1) := by
  induction a with
  | zero =>
    intro k m
    rw [evalA]
    simp only [Nat.pow_zero, Nat.one_mul]
    constructor
    · intro h
      split_ifs at h with h2 h0
      exact ⟨k / 3, by omega⟩
    · rintro ⟨q, hq⟩
      have hk0 : k % 3 = 0 := by omega
      rw [hk0]
      rfl
  | succ a ih =>
    intro k m
    rw [evalA]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs with h2 h0
    · simp only [false_iff]
      rintro ⟨q, hq⟩
      have hdiv : 3 ∣ 2 * k + 1 := ⟨3 ^ a * (6 * q + 1), by rw [hq]; ring⟩
      omega
    · simp only [false_iff]
      rintro ⟨q, hq⟩
      have hdiv : 3 ∣ 2 * k + 1 := ⟨3 ^ a * (6 * q + 1), by rw [hq]; ring⟩
      omega
    · rw [ih (k / 3) (m + 2 * (k / 3) + 3)]
      have hk1 : k % 3 = 1 := by omega
      have hk_eq : 2 * k + 1 = 3 * (2 * (k / 3) + 1) := by omega
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q, by rw [hk_eq, hq, pow_succ']; ring⟩
      · rintro ⟨q, hq⟩
        rw [hk_eq, pow_succ', mul_assoc] at hq
        exact ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq⟩

private theorem pow3_mod4 (a : ℕ) : 3 ^ a % 4 = if a % 2 = 0 then 1 else 3 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

/-- **Corollary (`COR-SIZE-BOUND`)**:
If `(a + k) % 2 = 1` and `2 * k + 1 < 7 * 3 ^ a`, then `evalA a k m ≠ none`
(because any halting witness `2 * k + 1 = 3 ^ a * (6 * q + 1)` must have `q` odd, hence `q ≥ 1`). -/
theorem evalA_ne_none_of_parity_lt {a k m : ℕ}
    (hpar : (a + k) % 2 = 1) (hlt : 2 * k + 1 < 7 * 3 ^ a) :
    evalA a k m ≠ none := by
  intro hnone
  obtain ⟨q, hq⟩ := (evalA_eq_none_iff a k m).mp hnone
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hq
    have h3 : 3 ^ a % 4 = (2 * k + 1) % 4 := by rw [hq]
    have hp := pow3_mod4 a
    split_ifs at hp <;> omega
  · have hge : 7 * 3 ^ a ≤ 3 ^ a * (6 * q + 1) := by
      have hq1 : 7 ≤ 6 * q + 1 := by omega
      calc 7 * 3 ^ a = 3 ^ a * 7 := Nat.mul_comm _ _
        _ ≤ 3 ^ a * (6 * q + 1) := Nat.mul_le_mul_left _ hq1
    omega

/-- **Key Telescoping Inequality**:
Whenever `evalA a k m = some (a', b', d')` with `b' ≥ 1`,
`3 ^ a' * (2 * k + 1) > 3 ^ a * (2 * b' - 1)`. -/
theorem evalA_telescoping_bound (a : ℕ) : ∀ (k m a' b' d' : ℕ),
    evalA a k m = some (a', b', d') →
    b' ≥ 1 →
    3 ^ a * (2 * b' - 1) < 3 ^ a' * (2 * k + 1) := by
  induction a with
  | zero =>
    intro k m a' b' d' hev hb'
    rw [evalA] at hev
    simp only [↓reduceIte] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      simp only [Nat.zero_add, pow_one, pow_zero]
      omega
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      simp only [pow_zero]
      omega
  | succ a ih =>
    intro k m a' b' d' hev hb'
    rw [evalA] at hev
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      have h3pos : 0 < 3 ^ a := Nat.pos_of_ne_zero (pow_ne_zero a (by decide))
      have hlt : 3 * (2 * (k / 3) - 1) < 9 * (2 * k + 1) := by omega
      calc 3 ^ (a + 1) * (2 * (k / 3) - 1)
          = 3 ^ a * (3 * (2 * (k / 3) - 1)) := by rw [pow_succ]; ring
        _ < 3 ^ a * (9 * (2 * k + 1)) := Nat.mul_lt_mul_of_pos_left hlt h3pos
        _ = 3 ^ (a + 1 + 1) * (2 * k + 1) := by rw [pow_succ, pow_succ]; ring
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      have h3pos : 0 < 3 ^ a := Nat.pos_of_ne_zero (pow_ne_zero a (by decide))
      have hlt : 3 * (2 * (k / 3) - 1) < 2 * k + 1 := by omega
      calc 3 ^ (a + 1) * (2 * (k / 3) - 1)
          = 3 ^ a * (3 * (2 * (k / 3) - 1)) := by rw [pow_succ]; ring
        _ < 3 ^ a * (2 * k + 1) := Nat.mul_lt_mul_of_pos_left hlt h3pos
    · have hk1 : k % 3 = 1 := by omega
      have hih := ih (k / 3) (m + 2 * (k / 3) + 3) a' b' d' hev hb'
      calc 3 ^ (a + 1) * (2 * b' - 1)
          = 3 * (3 ^ a * (2 * b' - 1)) := by rw [pow_succ']; ring
        _ < 3 * (3 ^ a' * (2 * (k / 3) + 1)) := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 3 ^ a' * (3 * (2 * (k / 3) + 1)) := by ring
        _ = 3 ^ a' * (2 * k + 1) := by congr 1; omega

/-- Contrapositive form of `THM-DRAINB-SHIELD`: if `a % 2 = b % 2` and `drainB a b d = none`,
then `2 * b ≥ 7 * 3 ^ a + 1` (i.e. `2 * b - 1 ≥ 7 * 3 ^ a`). -/
theorem drainB_eq_none_bound (b : ℕ) : ∀ (a d : ℕ),
    a % 2 = b % 2 → drainB a b d = none → 7 * 3 ^ a + 1 ≤ 2 * b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d hpar hdr
    rw [drainB] at hdr
    split_ifs at hdr with hb0
    rcases hev : evalA a (b - 1) (d + 2 * b + 3) with _ | ⟨a', b', d'⟩
    · by_contra hlt
      have hlt' : 2 * (b - 1) + 1 < 7 * 3 ^ a := by omega
      exact evalA_ne_none_of_parity_lt (by omega) hlt' hev
    · rw [hev, Option.bind_some] at hdr
      have hle := evalA_b_le_div3 a (b - 1) (d + 2 * b + 3) a' b' d' hev
      have hlt_b : b' < b := by omega
      dsimp only at hdr
      simp only [hlt_b, ↓reduceIte] at hdr
      have hb'pos : b' ≥ 1 := by
        rcases eq_or_ne b' 0 with rfl | hne
        · rw [drainB] at hdr
          simp at hdr
        · omega
      have hp_par := evalA_parity a (b - 1) (d + 2 * b + 3) a' b' d' (by omega) hev
      have hih := ih b' hlt_b a' d' hp_par hdr
      have htel := evalA_telescoping_bound a (b - 1) (d + 2 * b + 3) a' b' d' hev hb'pos
      have hb'_ge : 7 * 3 ^ a' ≤ 2 * b' - 1 := by omega
      have hprod : 3 ^ a' * (7 * 3 ^ a) < 3 ^ a' * (2 * b - 1) := by
        calc 3 ^ a' * (7 * 3 ^ a)
            = 3 ^ a * (7 * 3 ^ a') := by ring
          _ ≤ 3 ^ a * (2 * b' - 1) := Nat.mul_le_mul_left _ hb'_ge
          _ < 3 ^ a' * (2 * (b - 1) + 1) := htel
          _ = 3 ^ a' * (2 * b - 1) := by congr 1; omega
      have hcancel := Nat.lt_of_mul_lt_mul_left hprod
      omega

/-- **Theorem (`THM-DRAINB-SHIELD`)**:
For all `a, b, d : ℕ` with `a % 2 = b % 2`, if `2 * b ≤ 7 * 3 ^ a`, then `drainB a b d ≠ none`. -/
theorem drainB_ne_none_of_shield {a b d : ℕ}
    (hpar : a % 2 = b % 2) (hshield : 2 * b ≤ 7 * 3 ^ a) :
    drainB a b d ≠ none := by
  intro hnone
  have hge := drainB_eq_none_bound b a d hpar hnone
  omega

/-- **Corollary (`THM-HALT1-CORRIDOR`)**:
Any even-`a` state `.D a d` that halts in one `highLevelNext` step must lie inside the narrow
logarithmic corridor around `a = d` (`7 * 3 ^ (a - d - 5) ≤ 2 * d + 5` when `a > d`, and
`7 * 3 ^ (d + 1 - a) ≤ 2 * a + 1` when `a ≤ d`). -/
theorem highLevelNext_eq_none_corridor {a d : ℕ}
    (ha : a % 2 = 0) (hnone : highLevelNext (.D a d) = none) :
    a ≥ 4 ∧
      ((a > d ∧ (a = d + 2 ∨ 7 * 3 ^ (a - d - 5) ≤ 2 * d + 5)) ∨
       (a ≤ d ∧ 7 * 3 ^ (d + 1 - a) ≤ 2 * a + 1)) := by
  dsimp [highLevelNext] at hnone
  have ha_odd : ¬ (a % 2 = 1) := by omega
  simp only [ha_odd, ↓reduceIte] at hnone
  split_ifs at hnone with h1 h2 h3 h4 h5 h6
  · have hsh := drainB_eq_none_bound 2 (d + 1) 2 (by omega) hnone
    have hpow : 3 ^ (d + 1) ≥ 3 := by
      have : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' 3 d
      have hp : 3 ^ d ≥ 1 := Nat.pos_of_ne_zero (pow_ne_zero d (by decide))
      omega
    omega
  · have hsh := drainB_eq_none_bound (d + 3) (a - d - 5) 5 (by omega) hnone
    refine ⟨by omega, Or.inl ⟨by omega, Or.inr (by omega)⟩⟩
  · have hsh := drainB_eq_none_bound (d + 2) (a - d - 2) 2 (by omega) hnone
    have hpow : 3 ^ (a - d - 5) ≤ 3 ^ (a - d - 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨by omega, Or.inl ⟨by omega, Or.inr (by omega)⟩⟩
  · have hsh := drainB_eq_none_bound a 0 2 (by omega) hnone
    simp only [pow_zero, Nat.mul_one] at hsh
    exact ⟨by omega, Or.inl ⟨by omega, Or.inl h5⟩⟩
  · have hsh := drainB_eq_none_bound (a - 1) (d + 4 - a) 3 (by omega) hnone
    have ha4 : a ≥ 4 := by
      rcases eq_or_ne a 2 with rfl | ha2
      · have : 3 ^ (d + 4 - 2) ≥ 1 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
        omega
      · omega
    rcases Nat.lt_or_ge d a with hda | hda
    · have hpow : 3 ^ (a - d - 5) = 1 := by
        have : a - d - 5 = 0 := by omega
        rw [this, pow_zero]
      exact ⟨ha4, Or.inl ⟨hda, Or.inr (by omega)⟩⟩
    · have hpow : 3 ^ (d + 1 - a) ≤ 3 ^ (d + 4 - a) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨ha4, Or.inr ⟨hda, by omega⟩⟩
  · have had : a ≤ d := by omega
    rcases hev : evalA (d + 1 - a) a (2 * a + 5) with _ | ⟨a', b', d'⟩
    · by_contra hlt
      push Not at hlt
      rcases eq_or_ne a 2 with rfl | ha2
      · have hlt2 : 2 * 2 + 1 < 7 * 3 ^ (d + 1 - 2) := by
          have hp : 3 ^ (d + 1 - 2) ≥ 1 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
          omega
        exact evalA_ne_none_of_parity_lt (by omega) hlt2 hev
      · have ha4 : a ≥ 4 := by omega
        have hlt2 : 2 * a + 1 < 7 * 3 ^ (d + 1 - a) := (hlt ha4).2 had
        exact evalA_ne_none_of_parity_lt (by omega) hlt2 hev
    · rw [hev, Option.bind_some] at hnone
      have hb'pos : b' ≥ 1 := by
        rcases eq_or_ne b' 0 with rfl | hne
        · rw [drainB] at hnone
          simp at hnone
        · omega
      have hp_par := evalA_parity (d + 1 - a) a (2 * a + 5) a' b' d' (by omega) hev
      have hsh := drainB_eq_none_bound b' a' d' hp_par hnone
      have htel := evalA_telescoping_bound (d + 1 - a) a (2 * a + 5) a' b' d' hev hb'pos
      have hb'_ge : 7 * 3 ^ a' ≤ 2 * b' - 1 := by omega
      have hprod : 3 ^ a' * (7 * 3 ^ (d + 1 - a)) < 3 ^ a' * (2 * a + 1) := by
        calc 3 ^ a' * (7 * 3 ^ (d + 1 - a))
            = 3 ^ (d + 1 - a) * (7 * 3 ^ a') := by ring
          _ ≤ 3 ^ (d + 1 - a) * (2 * b' - 1) := Nat.mul_le_mul_left _ hb'_ge
          _ < 3 ^ a' * (2 * a + 1) := htel
      have hcancel := Nat.lt_of_mul_lt_mul_left hprod
      have hp : 3 ^ (d + 1 - a) ≥ 1 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      exact ⟨by omega, Or.inr ⟨had, by omega⟩⟩

end Holdout623
