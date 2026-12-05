import Holdout623.GrowthAndAutomata

/-!
# Exponential Underflow-Image Strip, Multi-Step Recovery Towers & Pure Base-3 Coordinates

This module strengthens the Phase 4–5 theory in four directions:

1. **Pure Base-3 Coordinate Law (`highLevelNext_even_pure_base3`)**:
   On the reachable even-`a` invariant sector (`a % 2 = 0`), `highLevelNext (.D a d)` performs
   *zero* binary divisions or multiplications, reducing directly to six pure base-3 `drainB` /
   affine branches.
2. **Exact Zero-Underflow Mass-Increment Laws (`evenNext_cascade_mass_eq`, `evenNext_turnaround_mass_eq`)**:
   Using `2 * deltaA b + theta b = 2 * roundsL b`, every zero-underflow Cascade step increases
   `evenMass` by `4 + 2 * roundsL β`, and every zero-underflow Turnaround step (`x ≥ 1 ∨ d % 2 = 0`)
   satisfies `evenMass s₁ = 2 * x₀ + 2 * d₀ + c + 2 * roundsL β`.
3. **Sharp Exponential Underflow-Image Strip (`drainB_underflow_exp_bound`, `evenNext_underflow_exp_bound`,
   `predecessor_no_underflow_of_lt_pow3`, `evenNext_unique_predecessor_per_cone_of_lt_pow3`)**:
   Every harmless-underflow transition in `EvenState` crushes its output `.D x₁ d₁` into the
   logarithmic boundary strip `3 ^ (2 * x₁ + 2) + 3 ≤ 2 * d₁`, exponentially sharpening the
   linear cone `6 * x₁ + 6 ≤ d₁`. Outside that logarithmic strip (and `d' ≠ 14`), *zero*
   underflowing predecessors exist and global in-degree in `EvenState` is at most `2`.
4. **Arbitrary-Horizon Post-Underflow Safe Cascade Towers (`cascade_safe_tower`,
   `post_underflow_multi_step_safe_tower`)**:
   Whenever `5 ^ k * (2 * d + 14) ≤ 2 * x`, `.D x d` executes `k` consecutive `evenNext` steps with
   zero underflows and zero halting. Combining with `3 ^ (2 * x₁ + 2) + 3 ≤ 2 * d₁` proves that
   harmless underflows at larger `x₁` self-heal not merely for `1` step, but across an arbitrarily
   long tower of `k + 1` guaranteed zero-underflow non-halting transitions.
-/

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

private theorem pow3_pos_rb (n : ℕ) : 1 ≤ 3 ^ n :=
  Nat.pos_of_ne_zero (pow_ne_zero n (by decide))

private theorem pow5_pos_rb (n : ℕ) : 1 ≤ 5 ^ n :=
  Nat.pos_of_ne_zero (pow_ne_zero n (by decide))

private theorem exists_pow3_sandwich_rb : ∀ {b : ℕ}, 1 ≤ b →
    ∃ m : ℕ, 3 ^ m < 2 * b ∧ 2 * b ≤ 3 ^ (m + 1)
  | 0, hb => by omega
  | 1, _ => ⟨0, by decide, by decide⟩
  | b + 2, _ => by
    obtain ⟨m, hgt, hle⟩ := exists_pow3_sandwich_rb (b := b + 1) (by omega)
    by_cases hnext : 2 * (b + 2) ≤ 3 ^ (m + 1)
    · exact ⟨m, by omega, hnext⟩
    · refine ⟨m + 1, by omega, ?_⟩
      rw [pow_succ']
      have hp := pow3_pos_rb (m + 1)
      omega

/-! ## 1. Pure Base-3 Coordinate Formula on Even `HighLevelState` -/

private theorem map_evenToHigh_drainBEven {α β δ : ℕ} (hpar : α % 2 = β % 2) :
    Option.map evenToHigh (drainBEven α β δ) = drainB α β δ := by
  unfold drainBEven
  rcases hdr : drainB α β δ with _ | ⟨a', d'⟩
  · rfl
  · have ha' := drainB_even β α δ a' d' hpar hdr
    dsimp [Option.map, evenToHigh]
    congr 1; congr 1; omega

/-- **Theorem (`THM-PURE-BASE3-EVEN-SECTOR`)**:
On the invariant sector `a % 2 = 0`, `highLevelNext (.D a d)` involves *no* division or
multiplication by `2`; every transition is a direct affine shift or `drainB` call in `(a, d)`. -/
theorem highLevelNext_even_pure_base3 (a d : ℕ) (heven : a % 2 = 0) :
    highLevelNext (.D a d) =
      if a = 0 ∧ d % 2 = 1 then some (.D (d - 1) 14)
      else if a = 0 then some (.D d 7)
      else if d % 2 = 1 ∧ a ≥ d + 5 then drainB (a - d - 5) (d + 3) 5
      else if d % 2 = 1 then drainB (d + 4 - a) (a - 1) 3
      else if a ≥ d + 2 then drainB (a - d - 2) (d + 2) 2
      else drainB (d + 1 - a) (a + 1) 0 := by
  have hcomm := evenNext_commutes (.D (a / 2) d)
  have h2x : 2 * (a / 2) = a := by omega
  dsimp [evenToHigh] at hcomm
  rw [h2x] at hcomm
  rw [← hcomm]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hd1 : d % 2 = 1
    · simp only [hd1, and_self, ↓reduceIte, evenNext, Nat.zero_div, Option.map_some, evenToHigh]
      congr 1; congr 1; omega
    · have hd0 : d % 2 = 0 := by omega
      simp only [hd1, and_false, false_and, ↓reduceIte, evenNext, Nat.zero_div,
        show ¬ (0 ≥ d + 2) by omega]
      rw [map_evenToHigh_drainBEven (by omega)]
      simpa using drainB_succ_one_zero d
  · have hx_ne : a / 2 ≠ 0 := by omega
    by_cases hd1 : d % 2 = 1
    · by_cases hge : a ≥ d + 5
      · simp only [ha0, false_and, hd1, hge, and_self, ↓reduceIte, evenNext, hx_ne, h2x]
        exact map_evenToHigh_drainBEven (by omega)
      · simp only [ha0, false_and, hd1, hge, and_false, ↓reduceIte, evenNext, hx_ne, h2x]
        exact map_evenToHigh_drainBEven (by omega)
    · by_cases hge : a ≥ d + 2
      · simp only [ha0, false_and, hd1, hge, ↓reduceIte, evenNext, hx_ne, h2x]
        exact map_evenToHigh_drainBEven (by omega)
      · simp only [ha0, false_and, hd1, hge, ↓reduceIte, evenNext, hx_ne, h2x]
        exact map_evenToHigh_drainBEven (by omega)

/-! ## 2. Exact Zero-Underflow Mass-Increment Laws -/

/-- Exact identity `2 * deltaA b + theta b = 2 * roundsL b`. -/
theorem two_deltaA_add_theta_eq (b : ℕ) :
    2 * deltaA b + (theta b : ℤ) = 2 * (roundsL b : ℤ) := by
  have h := theta_eq_two_roundsL_sub_deltaA b
  omega

/-- **Theorem (`THM-CASCADE-EXACT-MASS-INCREMENT`)**:
Every zero-underflow Cascade step `evenNext (.D x₀ d₀) = some s₁` satisfies
`evenMass s₁ = evenMass (.D x₀ d₀) + 4 + 2 * roundsL (if d₀ % 2 = 1 then d₀ + 3 else d₀ + 2)`. -/
theorem evenNext_cascade_mass_eq {x₀ d₀ : ℕ} {s₁ : EvenState}
    (hcas : IsCascadeState (.D x₀ d₀) = true)
    (hno : NoUnderflowAt (.D x₀ d₀))
    (hstep : evenNext (.D x₀ d₀) = some s₁) :
    evenMass s₁ = evenMass (.D x₀ d₀) + 4 +
      2 * roundsL (if d₀ % 2 = 1 then d₀ + 3 else d₀ + 2) := by
  rcases s₁ with ⟨x₁, d₁⟩
  have hcas_or : (d₀ % 2 = 1 ∧ 2 * x₀ ≥ d₀ + 5) ∨ (d₀ % 2 = 0 ∧ 2 * x₀ ≥ d₀ + 2) := by
    dsimp [IsCascadeState] at hcas
    rcases Nat.mod_two_eq_zero_or_one d₀ with hpar | hpar <;> simp [hpar] at hcas ⊢ <;> omega
  unfold NoUnderflowAt at hno; dsimp only at hno
  dsimp [evenNext] at hstep
  split_ifs at hno hstep with h1 h2 h3 h4
  · exfalso; omega
  · have hd1 : d₀ % 2 = 1 := h2.1
    simp only [hd1, ↓reduceIte]
    unfold drainBEven at hstep
    obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (d₀ + 3) (2 * x₀ - d₀ - 5) 5 hno
    rw [hdr] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hpar := deltaA_parity (d₀ + 3)
    dsimp [evenMass]
    omega
  · exfalso; omega
  · simp only [h3, ↓reduceIte]
    unfold drainBEven at hstep
    obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (d₀ + 2) (2 * x₀ - d₀ - 2) 2 hno
    rw [hdr] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hpar := deltaA_parity (d₀ + 2)
    dsimp [evenMass]
    omega
  · exfalso; omega

/-- **Theorem (`THM-TURNAROUND-EXACT-MASS-FORMULA`)**:
Every non-shortcut zero-underflow Turnaround step `evenNext (.D x₀ d₀) = some s₁` satisfies
`evenMass s₁ = 2 * x₀ + 2 * d₀ + (if d₀ % 2 = 1 then 8 else 5) +
  2 * roundsL (if d₀ % 2 = 1 then 2 * x₀ - 1 else 2 * x₀ + 1)`. -/
theorem evenNext_turnaround_mass_eq {x₀ d₀ : ℕ} {s₁ : EvenState}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hnoshort : ¬ (x₀ = 0 ∧ d₀ % 2 = 1))
    (hno : NoUnderflowAt (.D x₀ d₀))
    (hstep : evenNext (.D x₀ d₀) = some s₁) :
    evenMass s₁ = 2 * x₀ + 2 * d₀ + (if d₀ % 2 = 1 then 8 else 5) +
      2 * roundsL (if d₀ % 2 = 1 then 2 * x₀ - 1 else 2 * x₀ + 1) := by
  rcases s₁ with ⟨x₁, d₁⟩
  have hturn_and : ¬ (d₀ % 2 = 1 ∧ 2 * x₀ ≥ d₀ + 5) ∧ ¬ (d₀ % 2 = 0 ∧ 2 * x₀ ≥ d₀ + 2) := by
    dsimp [IsCascadeState] at hturn
    rcases Nat.mod_two_eq_zero_or_one d₀ with hpar | hpar <;> simp [hpar] at hturn ⊢ <;> omega
  unfold NoUnderflowAt at hno; dsimp only at hno
  dsimp [evenNext] at hstep
  split_ifs at hno hstep with h1 h2 h3
  · exfalso; exact hturn_and.1 h1
  · simp only [h2, ↓reduceIte]
    unfold drainBEven at hstep
    obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 hno
    rw [hdr] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hpar := deltaA_parity (2 * x₀ - 1)
    dsimp [evenMass]
    omega
  · exfalso; omega
  · simp only [h2, ↓reduceIte]
    unfold drainBEven at hstep
    obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 hno
    rw [hdr] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hpar := deltaA_parity (2 * x₀ + 1)
    dsimp [evenMass]
    omega

/-! ## 3. Sharp Exponential Underflow-Image Strip & Logarithmic Cone Uniqueness -/

/-- **Theorem (`THM-EXPONENTIAL-UNDERFLOW-DRAINB`)**:
Whenever `drainB a b d = some (.D a' d')` undergoes at least one internal underflow (`a < minA b`),
`3 ^ (a' + 2) + 2 * d + 3 ≤ 2 * d'`. -/
theorem drainB_underflow_exp_bound {a b d a' d' : ℕ}
    (hunder : a < minA b)
    (hdr : drainB a b d = some (.D a' d')) :
    3 ^ (a' + 2) + 2 * d + 3 ≤ 2 * d' := by
  have hb1 : 1 ≤ b := by
    rcases eq_or_ne b 0 with rfl | hne
    · simp at hunder
    · omega
  obtain ⟨m, hm_gt, hm_le⟩ := exists_pow3_sandwich_rb hb1
  obtain ⟨_, ha'_le⟩ := drainB_underflow_a_le (m + 1) b a d a' d' hunder hm_le hdr
  have hpow_le : 3 ^ (a' + 2) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) ha'_le
  have hpow_succ : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have hd_ge := drainB_d_ge_three_mul b a d a' d' hdr
  omega

/-- **Theorem (`THM-EXPONENTIAL-UNDERFLOW-EVENNEXT`)**:
Whenever `evenNext s₀ = some (.D x₁ d₁)` experiences at least one internal underflow
(`¬ NoUnderflowAt s₀`), the output lies inside the logarithmic strip
`3 ^ (2 * x₁ + 2) + 3 ≤ 2 * d₁`. -/
theorem evenNext_underflow_exp_bound {s₀ : EvenState} {x₁ d₁ : ℕ}
    (hunder : ¬ NoUnderflowAt s₀)
    (hstep : evenNext s₀ = some (.D x₁ d₁)) :
    3 ^ (2 * x₁ + 2) + 3 ≤ 2 * d₁ := by
  rcases s₀ with ⟨x₀, d₀⟩
  unfold NoUnderflowAt at hunder; dsimp only at hunder
  dsimp [evenNext] at hstep
  split_ifs at hunder hstep
  · exact absurd trivial hunder
  all_goals
    unfold drainBEven at hstep
    rcases hdrB : drainB _ _ _ with _ | ⟨a₁, d₁'⟩
    · rw [hdrB] at hstep; cases hstep
    · rw [hdrB] at hstep
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
      have ha_even : a₁ % 2 = 0 := drainB_even _ _ _ a₁ d₁' (by omega) hdrB
      have ha_eq : a₁ = 2 * x₁ := by omega
      rw [ha_eq] at hdrB
      have hexp := drainB_underflow_exp_bound (by omega) hdrB
      omega

/-- **Theorem (`THM-LT-POW3-NO-UNDERFLOW-PREDECESSOR`)**:
Every state `.D x' d'` satisfying `2 * d' < 3 ^ (2 * x' + 2) + 3` admits *zero* underflowing
predecessors anywhere in `EvenState`. -/
theorem predecessor_no_underflow_of_lt_pow3 {s₀ : EvenState} {x' d' : ℕ}
    (hlt : 2 * d' < 3 ^ (2 * x' + 2) + 3)
    (hstep : evenNext s₀ = some (.D x' d')) :
    NoUnderflowAt s₀ := by
  by_contra hunder
  have hexp := evenNext_underflow_exp_bound hunder hstep
  omega

private theorem eq_of_drainBEven_noUnderflow_rb {α₁ α₂ β₁ β₂ δ x' d' : ℕ}
    (hpar_α₁ : α₁ % 2 = β₁ % 2) (hpar_α₂ : α₂ % 2 = β₂ % 2)
    (hm₁ : minA β₁ ≤ α₁) (hm₂ : minA β₂ ≤ α₂)
    (hpar_β : β₁ % 2 = β₂ % 2)
    (hs₁ : drainBEven α₁ β₁ δ = some (.D x' d'))
    (hs₂ : drainBEven α₂ β₂ δ = some (.D x' d')) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  unfold drainBEven at hs₁ hs₂
  obtain ⟨hdr₁, hnn₁, _⟩ := drainB_eq_of_ge_minA β₁ α₁ δ hm₁
  obtain ⟨hdr₂, hnn₂, _⟩ := drainB_eq_of_ge_minA β₂ α₂ δ hm₂
  rw [hdr₁] at hs₁; rw [hdr₂] at hs₂
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁ hs₂
  have hβ_eq : β₁ = β₂ := psi_injective_of_parity hpar_β (by omega)
  subst hβ_eq
  have hd_par := deltaA_parity β₁
  generalize deltaA β₁ = del at hs₁ hs₂ hnn₁ hnn₂ hd_par
  exact ⟨by omega, rfl⟩

/-- **Theorem (`THM-EXPONENTIAL-CONE-UNIQUE-PREDECESSOR`)**:
Every state `.D x' d'` satisfying `2 * d' < 3 ^ (2 * x' + 2) + 3` and `d' ≠ 14` (complement of an
exponentially thin logarithmic boundary strip) has **at most one Cascade predecessor and at most
one Turnaround predecessor** across all of `EvenState` (global in-degree `≤ 2`). -/
theorem evenNext_unique_predecessor_per_cone_of_lt_pow3 {x' d' x₁ d₁ x₂ d₂ : ℕ}
    (hlt : 2 * d' < 3 ^ (2 * x' + 2) + 3)
    (hd14 : d' ≠ 14)
    (hs₁ : evenNext (.D x₁ d₁) = some (.D x' d'))
    (hs₂ : evenNext (.D x₂ d₂) = some (.D x' d'))
    (hcone : IsCascadeState (.D x₁ d₁) = IsCascadeState (.D x₂ d₂)) :
    x₁ = x₂ ∧ d₁ = d₂ := by
  have hno₁ := predecessor_no_underflow_of_lt_pow3 hlt hs₁
  have hno₂ := predecessor_no_underflow_of_lt_pow3 hlt hs₂
  have hcone_iff :
      ((d₁ % 2 = 1 ∧ 2 * x₁ ≥ d₁ + 5) ∨ (d₁ % 2 = 0 ∧ 2 * x₁ ≥ d₁ + 2)) ↔
      ((d₂ % 2 = 1 ∧ 2 * x₂ ≥ d₂ + 5) ∨ (d₂ % 2 = 0 ∧ 2 * x₂ ≥ d₂ + 2)) := by
    dsimp [IsCascadeState] at hcone
    rcases Nat.mod_two_eq_zero_or_one d₁ with hd10 | hd11 <;>
      rcases Nat.mod_two_eq_zero_or_one d₂ with hd20 | hd21
    · simp [hd10, hd20] at hcone ⊢; omega
    · simp [hd10, hd21] at hcone ⊢; omega
    · simp [hd11, hd20] at hcone ⊢; omega
    · simp [hd11, hd21] at hcone ⊢; omega
  have hpar₁ : d' % 2 = (if (d₁ % 2 = 1 ∧ 2 * x₁ ≥ d₁ + 5) ∨ (d₁ % 2 = 0 ∧ 2 * x₁ ≥ d₁ + 2)
      then d₁ % 2 else 1 - d₁ % 2) := by
    unfold NoUnderflowAt at hno₁; dsimp only at hno₁
    dsimp [evenNext] at hs₁
    split_ifs at hno₁ hs₁
    · simp only [Option.some.injEq, EvenState.D.injEq] at hs₁; exact absurd hs₁.2.symm hd14
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (d₁ + 3)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (d₁ + 3) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (2 * x₁ - 1)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (2 * x₁ - 1) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (d₁ + 2)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (d₁ + 2) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (2 * x₁ + 1)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (2 * x₁ + 1) = p at hd_eq hp
      split_ifs <;> omega
  have hpar₂ : d' % 2 = (if (d₂ % 2 = 1 ∧ 2 * x₂ ≥ d₂ + 5) ∨ (d₂ % 2 = 0 ∧ 2 * x₂ ≥ d₂ + 2)
      then d₂ % 2 else 1 - d₂ % 2) := by
    unfold NoUnderflowAt at hno₂; dsimp only at hno₂
    dsimp [evenNext] at hs₂
    split_ifs at hno₂ hs₂
    · simp only [Option.some.injEq, EvenState.D.injEq] at hs₂; exact absurd hs₂.2.symm hd14
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (d₂ + 3)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (d₂ + 3) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (2 * x₂ - 1)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (2 * x₂ - 1) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (d₂ + 2)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (d₂ + 2) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (2 * x₂ + 1)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (2 * x₂ + 1) = p at hd_eq hp
      split_ifs <;> omega
  unfold NoUnderflowAt at hno₁ hno₂; dsimp only at hno₁ hno₂
  dsimp [evenNext] at hs₁ hs₂
  split_ifs at hno₁ hs₁ <;> split_ifs at hno₂ hs₂
  all_goals
    try (simp only [Option.some.injEq, EvenState.D.injEq] at hs₁; exact absurd hs₁.2.symm hd14)
    try (simp only [Option.some.injEq, EvenState.D.injEq] at hs₂; exact absurd hs₂.2.symm hd14)
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_rb (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_rb (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_rb (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_rb (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega

/-! ## 4. Arbitrary-Horizon Safe Cascade Towers & Multi-Step Post-Underflow Recovery -/

/-- Sharp linear bound `theta b ≤ b + 4` valid across all `b : ℕ` (with equality at `b = 2, 4`). -/
theorem theta_le_add_four (b : ℕ) : theta b ≤ b + 4 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rcases j with _ | _ | j'
        · rw [hb_eq, theta_3j1]; simp
        · rw [hb_eq, theta_3j1]
          have : theta (0 + 1) = 4 := by rw [show (0 + 1 : ℕ) = 3 * 0 + 1 from rfl, theta_3j1]; simp
          omega
        · rw [hb_eq, theta_3j1]
          have hj := ih (j' + 1 + 1) (by omega)
          omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rcases j with _ | j'
        · rw [hb_eq, theta_3j2]
          have : theta (0 + 1) = 4 := by rw [show (0 + 1 : ℕ) = 3 * 0 + 1 from rfl, theta_3j1]; simp
          omega
        · rw [hb_eq, theta_3j2]
          have hj := ih (j' + 1 + 1) (by omega)
          omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, theta_3j3]
        have hj := ih j (by omega)
        omega

/-- Linear upper bound `psi b ≤ 4 * b + 4` across all `b : ℕ`. -/
theorem psi_le_four_mul_add_four (b : ℕ) : psi b ≤ 4 * b + 4 := by
  unfold psi
  have h := theta_le_add_four b
  omega

/-- Linear upper bound `minA b ≤ b` across all `b : ℕ`. -/
theorem minA_le_self (b : ℕ) : minA b ≤ b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, minA_3j1]; have := ih j (by omega); omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, minA_3j2]; have := ih (j + 1) (by omega); omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, minA_3j3]; have := ih j (by omega); omega

/-- Linear two-sided bound `-(b : ℤ) ≤ deltaA b ∧ deltaA b ≤ (b : ℤ)` across all `b : ℕ`. -/
theorem deltaA_linear_bounds (b : ℕ) : -(b : ℤ) ≤ deltaA b ∧ deltaA b ≤ (b : ℤ) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, deltaA_3j1]; have := ih j (by omega); omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, deltaA_3j2]; have := ih (j + 1) (by omega); omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, deltaA_3j3]; have := ih j (by omega); omega

/-- Predicate asserting that `s : EvenState` executes `k` consecutive `evenNext` transitions
with *zero* internal underflows and *zero* halting. -/
def SafeZeroUnderflowSteps : ℕ → EvenState → Prop
  | 0, _ => True
  | k + 1, s => NoUnderflowAt s ∧ ∃ s' : EvenState, evenNext s = some s' ∧ SafeZeroUnderflowSteps k s'

/-- Option-monadic `k`-step iterate of `evenNext`. -/
def evenNextSteps : ℕ → EvenState → Option EvenState
  | 0, s => some s
  | k + 1, s =>
    match evenNext s with
    | none => none
    | some s' => evenNextSteps k s'

theorem evenNextSteps_ne_none_of_safe {k : ℕ} {s : EvenState}
    (h : SafeZeroUnderflowSteps k s) : evenNextSteps k s ≠ none := by
  induction k generalizing s with
  | zero => simp [evenNextSteps]
  | succ k ih =>
    obtain ⟨_, s', hs', hrest⟩ := h
    simp [evenNextSteps, hs', ih hrest]

/-- **Theorem (`THM-CASCADE-SAFE-TOWER`)**:
Whenever `5 ^ k * (2 * d + 14) ≤ 2 * x`, `.D x d` executes `k` consecutive `evenNext` steps in the
Cascade regime with **zero underflows and zero halting** (`SafeZeroUnderflowSteps k (.D x d)`). -/
theorem cascade_safe_tower (k : ℕ) : ∀ (x d : ℕ),
    5 ^ k * (2 * d + 14) ≤ 2 * x → SafeZeroUnderflowSteps k (.D x d) := by
  induction k with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    intro x d hbound
    have hp5 := pow5_pos_rb k
    have hpow_succ : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
    have h10d : 10 * d + 70 ≤ 2 * x := by
      have h1 : 5 * (2 * d + 14) ≤ 5 ^ k * (5 * (2 * d + 14)) := by
        simpa [one_mul] using Nat.mul_le_mul_right (5 * (2 * d + 14)) hp5
      have h2 : 5 ^ k * (5 * (2 * d + 14)) = 5 ^ (k + 1) * (2 * d + 14) := by
        rw [hpow_succ]; ring
      omega
    have hx_ne0 : x ≠ 0 := by omega
    have hno : NoUnderflowAt (.D x d) := by
      dsimp [NoUnderflowAt]
      split_ifs with h1 h2 h3
      · have hm := minA_le_self (d + 3)
        omega
      · omega
      · have hm := minA_le_self (d + 2)
        omega
      · omega
    by_cases hd1 : d % 2 = 1
    · have hm_le : minA (d + 3) ≤ 2 * x - d - 5 := by
        have hm := minA_le_self (d + 3); omega
      obtain ⟨hdr, hnn, _⟩ := drainB_eq_of_ge_minA (d + 3) (2 * x - d - 5) 5 hm_le
      set a' := ((2 * x - d - 5 : ℕ) + deltaA (d + 3)).toNat
      set d' := psi (d + 3) + 5
      have hstep : evenNext (.D x d) = some (.D (a' / 2) d') := by
        dsimp [evenNext, drainBEven]
        split_ifs
        all_goals try (exfalso; omega)
        rw [hdr]; rfl
      have hpar_da := deltaA_parity (d + 3)
      have hb_da := deltaA_linear_bounds (d + 3)
      have hpsi_le := psi_le_four_mul_add_four (d + 3)
      have ha'_even : a' % 2 = 0 := by omega
      have h2x'_ge : 2 * x - 2 * d - 8 ≤ 2 * (a' / 2) := by omega
      have hd'_le : 2 * d' + 14 ≤ 8 * d + 56 := by omega
      have hnext_bound : 5 ^ k * (2 * d' + 14) ≤ 2 * (a' / 2) := by
        have hmul1 : 5 ^ k * (2 * d' + 14) ≤ 5 ^ k * (8 * d + 56) :=
          Nat.mul_le_mul_left _ hd'_le
        have h2d8 : 2 * d + 8 ≤ 5 ^ k * (2 * d + 14) := by
          have h1 : 2 * d + 14 ≤ 5 ^ k * (2 * d + 14) := by
            simpa [one_mul] using Nat.mul_le_mul_right (2 * d + 14) hp5
          omega
        have hsum : 5 ^ k * (8 * d + 56) + 5 ^ k * (2 * d + 14) = 5 ^ (k + 1) * (2 * d + 14) := by
          rw [hpow_succ]; ring
        omega
      exact ⟨hno, ⟨.D (a' / 2) d', hstep, ih (a' / 2) d' hnext_bound⟩⟩
    · have hd0 : d % 2 = 0 := by omega
      have hm_le : minA (d + 2) ≤ 2 * x - d - 2 := by
        have hm := minA_le_self (d + 2); omega
      obtain ⟨hdr, hnn, _⟩ := drainB_eq_of_ge_minA (d + 2) (2 * x - d - 2) 2 hm_le
      set a' := ((2 * x - d - 2 : ℕ) + deltaA (d + 2)).toNat
      set d' := psi (d + 2) + 2
      have hstep : evenNext (.D x d) = some (.D (a' / 2) d') := by
        dsimp [evenNext, drainBEven]
        split_ifs
        all_goals try (exfalso; omega)
        rw [hdr]; rfl
      have hpar_da := deltaA_parity (d + 2)
      have hb_da := deltaA_linear_bounds (d + 2)
      have hpsi_le := psi_le_four_mul_add_four (d + 2)
      have ha'_even : a' % 2 = 0 := by omega
      have h2x'_ge : 2 * x - 2 * d - 4 ≤ 2 * (a' / 2) := by omega
      have hd'_le : 2 * d' + 14 ≤ 8 * d + 42 := by omega
      have hnext_bound : 5 ^ k * (2 * d' + 14) ≤ 2 * (a' / 2) := by
        have hmul1 : 5 ^ k * (2 * d' + 14) ≤ 5 ^ k * (8 * d + 42) :=
          Nat.mul_le_mul_left _ hd'_le
        have h2d4 : 2 * d + 4 ≤ 5 ^ k * (2 * d + 28) := by
          have h1 : 2 * d + 28 ≤ 5 ^ k * (2 * d + 28) := by
            simpa [one_mul] using Nat.mul_le_mul_right (2 * d + 28) hp5
          omega
        have hsum : 5 ^ k * (8 * d + 42) + 5 ^ k * (2 * d + 28) = 5 ^ (k + 1) * (2 * d + 14) := by
          rw [hpow_succ]; ring
        omega
      exact ⟨hno, ⟨.D (a' / 2) d', hstep, ih (a' / 2) d' hnext_bound⟩⟩

/-- **Theorem (`THM-POST-UNDERFLOW-MULTI-STEP-TOWER`)**:
Every harmless underflow `¬ NoUnderflowAt s₀` with `evenNext s₀ = some (.D x₁ d₁)` satisfies
`3 ^ (2 * x₁ + 2) + 3 ≤ 2 * d₁`, and for *every* `k : ℕ` with
`2 * (5 ^ k * (16 * x₁ + 42) + 4 * x₁ + 2) ≤ 3 ^ (2 * x₁ + 2) + 3`
(an arbitrarily long horizon `k = Θ(x₁)` since `3 ^ 2 = 9 > 5`), `.D x₁ d₁` is guaranteed to
execute `k + 1` consecutive subsequent `evenNext` transitions (`1` Turnaround + `k` Cascade)
with **zero underflows and zero halting**! -/
theorem post_underflow_multi_step_safe_tower {s₀ : EvenState} {x₁ d₁ k : ℕ}
    (hunder : ¬ NoUnderflowAt s₀)
    (hstep : evenNext s₀ = some (.D x₁ d₁))
    (hk : 2 * (5 ^ k * (16 * x₁ + 42) + 4 * x₁ + 2) ≤ 3 ^ (2 * x₁ + 2) + 3) :
    SafeZeroUnderflowSteps (k + 1) (.D x₁ d₁) := by
  have hexp := evenNext_underflow_exp_bound hunder hstep
  have hd₁_ge : 5 ^ k * (16 * x₁ + 42) + 4 * x₁ + 2 ≤ d₁ := by omega
  have hp5 := pow5_pos_rb k
  have hd₁_min : 42 ≤ d₁ := by
    have h1 : 16 * x₁ + 42 ≤ 5 ^ k * (16 * x₁ + 42) := by
      simpa [one_mul] using Nat.mul_le_mul_right (16 * x₁ + 42) hp5
    omega
  have h6x : 6 * x₁ + 6 ≤ d₁ := by
    have h1 : 16 * x₁ + 42 ≤ 5 ^ k * (16 * x₁ + 42) := by
      simpa [one_mul] using Nat.mul_le_mul_right (16 * x₁ + 42) hp5
    omega
  by_cases hshort : x₁ = 0 ∧ d₁ % 2 = 1
  · rcases hshort with ⟨rfl, hd1⟩
    have hno1 : NoUnderflowAt (.D 0 d₁) := by simp [NoUnderflowAt, hd1]
    have hstep1 : evenNext (.D 0 d₁) = some (.D ((d₁ - 1) / 2) 14) := by
      simp [evenNext, hd1]
    have hbound2 : 5 ^ k * (2 * 14 + 14) ≤ 2 * ((d₁ - 1) / 2) := by omega
    exact ⟨hno1, ⟨.D ((d₁ - 1) / 2) 14, hstep1, cascade_safe_tower k ((d₁ - 1) / 2) 14 hbound2⟩⟩
  · by_cases hd1 : d₁ % 2 = 1
    · have hx1_pos : 1 ≤ x₁ := by omega
      have hm_le : minA (2 * x₁ - 1) ≤ d₁ + 4 - 2 * x₁ := by
        have hm := minA_le_self (2 * x₁ - 1); omega
      have hno1 : NoUnderflowAt (.D x₁ d₁) := by
        dsimp [NoUnderflowAt]
        split_ifs
        all_goals try (exfalso; omega)
        exact hm_le
      obtain ⟨hdr, hnn, _⟩ := drainB_eq_of_ge_minA (2 * x₁ - 1) (d₁ + 4 - 2 * x₁) 3 hm_le
      set a₂ := ((d₁ + 4 - 2 * x₁ : ℕ) + deltaA (2 * x₁ - 1)).toNat
      set d₂ := psi (2 * x₁ - 1) + 3
      have hstep1 : evenNext (.D x₁ d₁) = some (.D (a₂ / 2) d₂) := by
        dsimp [evenNext, drainBEven]
        split_ifs
        all_goals try (exfalso; omega)
        rw [hdr]; rfl
      have hpar_da := deltaA_parity (2 * x₁ - 1)
      have hb_da := deltaA_linear_bounds (2 * x₁ - 1)
      have hpsi_le := psi_le_four_mul_add_four (2 * x₁ - 1)
      have ha₂_even : a₂ % 2 = 0 := by omega
      have h2x₂_ge : d₁ + 5 - 4 * x₁ ≤ 2 * (a₂ / 2) := by omega
      have hd₂_le : 2 * d₂ + 14 ≤ 16 * x₁ + 20 := by omega
      have hbound2 : 5 ^ k * (2 * d₂ + 14) ≤ 2 * (a₂ / 2) := by
        have hmul1 : 5 ^ k * (2 * d₂ + 14) ≤ 5 ^ k * (16 * x₁ + 42) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact ⟨hno1, ⟨.D (a₂ / 2) d₂, hstep1, cascade_safe_tower k (a₂ / 2) d₂ hbound2⟩⟩
    · have hd0 : d₁ % 2 = 0 := by omega
      have hm_le : minA (2 * x₁ + 1) ≤ d₁ + 1 - 2 * x₁ := by
        have hm := minA_le_self (2 * x₁ + 1); omega
      have hno1 : NoUnderflowAt (.D x₁ d₁) := by
        dsimp [NoUnderflowAt]
        split_ifs
        all_goals try (exfalso; omega)
        exact hm_le
      obtain ⟨hdr, hnn, _⟩ := drainB_eq_of_ge_minA (2 * x₁ + 1) (d₁ + 1 - 2 * x₁) 0 hm_le
      set a₂ := ((d₁ + 1 - 2 * x₁ : ℕ) + deltaA (2 * x₁ + 1)).toNat
      set d₂ := psi (2 * x₁ + 1) + 0
      have hstep1 : evenNext (.D x₁ d₁) = some (.D (a₂ / 2) d₂) := by
        dsimp [evenNext, drainBEven]
        split_ifs
        all_goals try (exfalso; omega)
        rw [hdr]; rfl
      have hpar_da := deltaA_parity (2 * x₁ + 1)
      have hb_da := deltaA_linear_bounds (2 * x₁ + 1)
      have hpsi_le := psi_le_four_mul_add_four (2 * x₁ + 1)
      have ha₂_even : a₂ % 2 = 0 := by omega
      have h2x₂_ge : d₁ - 4 * x₁ ≤ 2 * (a₂ / 2) := by omega
      have hd₂_le : 2 * d₂ + 14 ≤ 16 * x₁ + 30 := by omega
      have hbound2 : 5 ^ k * (2 * d₂ + 14) ≤ 2 * (a₂ / 2) := by
        have hmul1 : 5 ^ k * (2 * d₂ + 14) ≤ 5 ^ k * (16 * x₁ + 42) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact ⟨hno1, ⟨.D (a₂ / 2) d₂, hstep1, cascade_safe_tower k (a₂ / 2) d₂ hbound2⟩⟩

end Holdout623
