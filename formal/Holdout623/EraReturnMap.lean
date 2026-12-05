import Holdout623.EraFiber

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-!
# Phase 7A: Unified Exact Closed-Form Era-Return Map & 1D-Driven Backward Reconstruction

This module completes the algebraic elimination of variable-length cascade loops in `eraNext`,
proving that the `eraFiberBase` sequence partitions all of `ℕ` for every `(x₀, p)` and yields a
single unified closed-form formula for `eraNext` across all `r ≥ 0` cascade counts:

1. **Global Injectivity of `turnInitD` (`turnInitD_injective`)**:
   `turnInitD x₀ p` is odd for `p = 0` and even for `p = 1`, with `turnInitD 0 1 = 14`,
   `turnInitD 1 1 = 10`, `turnInitD 2 1 = 12`, and `turnInitD x₀ 1 ≥ 18` for `x₀ ≥ 3`. Hence
   `turnInitD` is globally injective on `ℕ × {0, 1}` with *zero* shortcut collisions.
2. **Exact Threshold Spacing, Parity & Global `ℕ`-Partition (`eraFiberBase_succ_sub`,
   `eraFiberBase_mod_two`, `eraFiberBase_partition`)**:
   Consecutive fiber bases satisfy the exact identity
   `eraFiberBase x₀ p (k + 1) - eraFiberBase x₀ p k =
     casOffset (tauCasIter (k + 1) (turnInitD x₀ p)) - deltaA (eraFiberBeta x₀ p k)`,
   preserve parity `eraFiberBase x₀ p k % 2 = p`, and partition `ℕ` uniquely into `d₀ < B₀`
   (`r = 0`) and `[B_k, B_{k+1})` (`r = k + 1`).
3. **Unified Closed-Form Skew-Linear Gauss Era-Return Map (`eraNext_closed_form_zero`,
   `eraNext_closed_form_succ`)**:
   Whenever step `r` does not underflow, `eraNext (.D x₀ d₀) = some (.D x₁ d₁)` satisfies the
   exact closed-form law valid uniformly for `r = 0` and `r = k + 1`:
   - `d₁ = tauCasIter r (turnInitD x₀ (d₀ % 2))`
   - `2 * x₁ + (eraFiberBase x₀ (d₀ % 2) r - d₀) = casOffset d₁`
     (equivalently `d₀ + (casOffset d₁ - 2 * x₁) = eraFiberBase x₀ (d₀ % 2) r`).
4. **1D-Driven Backward Reconstruction & Branchwise Injectivity (`eraNext_backward_reconstruction`,
   `eraNext_unique_preimage_of_r`)**:
   Every Turnaround state `.D x₁ d₁` outside the thin underflow strip (`2 * d₁ < 3 ^ (2 * x₁ + 2) + 3`)
   reached from a Turnaround state `.D x₀ d₀` reconstructs `(x₀, d₀)` uniquely at each cascade
   depth `r` solely from `d₁ = tauCasIter r (turnInitD x₀ (d₀ % 2))` and the linear shift
   `casOffset d₁ - 2 * x₁`.
-/

/-! ## 1. Global Injectivity & Parity of `turnInitD` -/

theorem turnInitD_mod_two (x₀ : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 1) :
    turnInitD x₀ p % 2 = 1 - p := by
  dsimp [turnInitD]
  rcases hp with rfl | rfl
  · simp only [show ¬ (0 = 1) by decide, and_false, ↓reduceIte]
    have hpar := psi_parity (2 * x₀ + 1)
    omega
  · by_cases h0 : x₀ = 0
    · subst h0; decide
    · simp only [h0, false_and, ↓reduceIte]
      have hpar := psi_parity (2 * x₀ - 1)
      omega

private theorem psi_one_eq : psi 1 = 7 := by
  unfold psi
  rw [theta]
  simp

private theorem psi_three_eq : psi 3 = 9 := by
  unfold psi
  rw [theta]
  simp

/-- **Theorem (`THM-TURNINITD-GLOBAL-INJECTIVE`)**:
`turnInitD` is globally injective across all `(x₀, p) ∈ ℕ × {0, 1}` (even including the
`x₀ = 0, p = 1` shortcut `14`, since `psi 1 + 3 = 10`, `psi 3 + 3 = 12`, and `psi b + 3 ≥ 18`
for `b ≥ 5`). -/
theorem turnInitD_injective {x₁ p₁ x₂ p₂ : ℕ}
    (hp₁ : p₁ = 0 ∨ p₁ = 1) (hp₂ : p₂ = 0 ∨ p₂ = 1)
    (heq : turnInitD x₁ p₁ = turnInitD x₂ p₂) :
    x₁ = x₂ ∧ p₁ = p₂ := by
  have hm₁ := turnInitD_mod_two x₁ hp₁
  have hm₂ := turnInitD_mod_two x₂ hp₂
  have hp_eq : p₁ = p₂ := by omega
  subst hp_eq
  refine ⟨?_, rfl⟩
  rcases hp₁ with rfl | rfl
  · dsimp [turnInitD] at heq
    simp only [show ¬ (0 = 1) by decide, and_false, ↓reduceIte] at heq
    have hinj := psi_injective_of_parity (b₁ := 2 * x₁ + 1) (b₂ := 2 * x₂ + 1) (by omega) heq
    omega
  · dsimp [turnInitD] at heq
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      by_cases hx₂ : x₂ = 0
      · omega
      · exfalso
        simp only [and_self, ↓reduceIte, hx₂, false_and] at heq
        rcases (show x₂ = 1 ∨ x₂ = 2 ∨ 3 ≤ x₂ by omega) with rfl | rfl | hx₂3
        · rw [psi_one_eq] at heq; omega
        · rw [psi_three_eq] at heq; omega
        · have hge : 3 * (2 * x₂ - 1) ≤ psi (2 * x₂ - 1) := by unfold psi; omega
          omega
    · by_cases hx₂ : x₂ = 0
      · subst hx₂
        exfalso
        simp only [hx₁, false_and, ↓reduceIte, and_self] at heq
        rcases (show x₁ = 1 ∨ x₁ = 2 ∨ 3 ≤ x₁ by omega) with rfl | rfl | hx₁3
        · rw [psi_one_eq] at heq; omega
        · rw [psi_three_eq] at heq; omega
        · have hge : 3 * (2 * x₁ - 1) ≤ psi (2 * x₁ - 1) := by unfold psi; omega
          omega
      · simp only [hx₁, hx₂, false_and, ↓reduceIte] at heq
        have hinj := psi_injective_of_parity (b₁ := 2 * x₁ - 1) (b₂ := 2 * x₂ - 1)
          (by omega) (by omega)
        omega

/-! ## 2. Exact Threshold Spacing, Parity & Global `ℕ`-Partition of `eraFiberBase` -/

theorem casBase2X_succ_sub : ∀ (k d : ℕ),
    ((casBase2X (k + 1) d : ℤ) - casBase2X k d) =
      (casOffset (tauCasIter (k + 1) d) : ℤ) - deltaA (casBeta (tauCasIter k d))
  | 0, d => by
    simp only [casBase2X_succ, casBase2X_zero, tauCasIter_succ, tauCasIter_zero]
    have h := casBase2X_sub_deltaA_ge_minA 0 d
    rw [casBase2X_zero] at h
    omega
  | k + 1, d => by
    rw [casBase2X_succ (k + 1) d, casBase2X_succ k d,
        tauCasIter_succ (k + 1) d, tauCasIter_succ k d]
    have ih := casBase2X_succ_sub k (tauCas d)
    have h1 := casBase2X_sub_deltaA_ge_minA k d
    have h2 := casBase2X_sub_deltaA_ge_minA (k + 1) d
    omega

/-- **Lemma (`LEM-ERAFIBER-SUCC-SUB`)**:
Consecutive fiber thresholds satisfy the exact skew-linear difference equation
`eraFiberBase x₀ p (k + 1) - eraFiberBase x₀ p k =
  casOffset (tauCasIter (k + 1) (turnInitD x₀ p)) - deltaA (eraFiberBeta x₀ p k)`. -/
theorem eraFiberBase_succ_sub (x₀ : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 1) (k : ℕ) :
    ((eraFiberBase x₀ p (k + 1) : ℤ) - eraFiberBase x₀ p k) =
      (casOffset (tauCasIter (k + 1) (turnInitD x₀ p)) : ℤ) - deltaA (eraFiberBeta x₀ p k) := by
  dsimp [eraFiberBase, eraFiberBeta, turnInitD]
  split_ifs with hshort hp1
  · have hsub := casBase2X_succ_sub k 14
    omega
  · have hsub := casBase2X_succ_sub k (psi (2 * x₀ - 1) + 3)
    have hm1 := turn_odd_pos_margin x₀ k
    have hm2 := turn_odd_pos_margin x₀ (k + 1)
    omega
  · have hp0 : p = 0 := by omega
    have hsub := casBase2X_succ_sub k (psi (2 * x₀ + 1))
    have hm1 := turn_even_pos_margin x₀ k
    have hm2 := turn_even_pos_margin x₀ (k + 1)
    omega

theorem eraFiberBase_mod_two (x₀ : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 1) (k : ℕ) :
    eraFiberBase x₀ p k % 2 = p := by
  dsimp [eraFiberBase]
  rcases hp with rfl | rfl
  · simp only [show ¬ (0 = 1) by decide, and_false, ↓reduceIte]
    have hcb := casBase2X_even k (psi (2 * x₀ + 1))
    have hda := deltaA_parity (2 * x₀ + 1)
    have hm := turn_even_pos_margin x₀ k
    omega
  · by_cases h0 : x₀ = 0
    · subst h0
      simp only [and_self, ↓reduceIte]
      have hcb := casBase2X_even k 14
      omega
    · simp only [h0, false_and, ↓reduceIte]
      have hcb := casBase2X_even k (psi (2 * x₀ - 1) + 3)
      have hda := deltaA_parity (2 * x₀ - 1)
      have hm := turn_odd_pos_margin x₀ k
      omega

theorem eraFiberBase_mono_le (x₀ : ℕ) {p k₁ k₂ : ℕ} (hp : p = 0 ∨ p = 1) (hle : k₁ ≤ k₂) :
    eraFiberBase x₀ p k₁ ≤ eraFiberBase x₀ p k₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact Nat.le_refl _
  · have hsep := eraFiberBase_disjoint_lt (x₀ := x₀) hp hlt
    omega

theorem eraFiberBase_ge_add_four_mul (x₀ : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 1) :
    ∀ k : ℕ, eraFiberBase x₀ p 0 + 4 * k ≤ eraFiberBase x₀ p k
  | 0 => by omega
  | k + 1 => by
    have ih := eraFiberBase_ge_add_four_mul x₀ hp k
    have hgap := eraFiberBase_disjoint_lt (x₀ := x₀) hp (show k < k + 1 by omega)
    omega

/-- **Theorem (`THM-ERAFIBER-GLOBAL-PARTITION`)**:
For every `(x₀, d₀) : ℕ × ℕ`, either `d₀ < eraFiberBase x₀ (d₀ % 2) 0` (`r = 0` bucket), or
there exists a **unique** `k : ℕ` such that
`eraFiberBase x₀ (d₀ % 2) k ≤ d₀ ∧ d₀ < eraFiberBase x₀ (d₀ % 2) (k + 1)` (`r = k + 1` bucket). -/
theorem eraFiberBase_partition (x₀ d₀ : ℕ) :
    d₀ < eraFiberBase x₀ (d₀ % 2) 0 ∨
      ∃! k : ℕ, eraFiberBase x₀ (d₀ % 2) k ≤ d₀ ∧
        d₀ < eraFiberBase x₀ (d₀ % 2) (k + 1) := by
  set p := d₀ % 2
  have hp : p = 0 ∨ p = 1 := Nat.mod_two_eq_zero_or_one d₀
  by_cases hlt0 : d₀ < eraFiberBase x₀ p 0
  · exact Or.inl hlt0
  · right
    have hstep : ∀ n : ℕ, eraFiberBase x₀ p 0 ≤ d₀ → d₀ < eraFiberBase x₀ p (n + 1) →
        ∃ k ≤ n, eraFiberBase x₀ p k ≤ d₀ ∧ d₀ < eraFiberBase x₀ p (k + 1) := by
      intro n
      induction n with
      | zero =>
        intro h0 h1
        exact ⟨0, Nat.le_refl 0, h0, h1⟩
      | succ n ih =>
        intro h0 h2
        by_cases hmid : d₀ < eraFiberBase x₀ p (n + 1)
        · obtain ⟨k, hkn, hk⟩ := ih h0 hmid
          exact ⟨k, by omega, hk⟩
        · exact ⟨n + 1, Nat.le_refl _, by omega, h2⟩
    have htop : d₀ < eraFiberBase x₀ p (d₀ + 1) := by
      have hgrow := eraFiberBase_ge_add_four_mul x₀ hp (d₀ + 1)
      omega
    obtain ⟨k, _, hk_le, hk_lt⟩ := hstep d₀ (by omega) htop
    refine ⟨k, ⟨hk_le, hk_lt⟩, ?_⟩
    rintro k' ⟨hk'_le, hk'_lt⟩
    rcases lt_trichotomy k' k with hlt | rfl | hgt
    · exfalso
      have hmono := eraFiberBase_mono_le x₀ hp (show k' + 1 ≤ k by omega)
      omega
    · rfl
    · exfalso
      have hmono := eraFiberBase_mono_le x₀ hp (show k + 1 ≤ k' by omega)
      omega

/-! ## 3. Exact Closed-Form Evaluation of `cascadeRun` and `eraNext` -/

theorem cascadeRun_closed_form_zero {x₁ d₁ : ℕ}
    (hlt : 2 * x₁ < casBase2X 0 d₁) :
    cascadeRun (.D x₁ d₁) = some (.D x₁ (tauCasIter 0 d₁)) ∧
      2 * x₁ + (casBase2X 0 d₁ - 2 * x₁) = casOffset (tauCasIter 0 d₁) := by
  rw [casBase2X_zero] at hlt ⊢
  rw [tauCasIter_zero]
  have hncas : IsCascadeState (.D x₁ d₁) = false := by
    by_cases hc : IsCascadeState (.D x₁ d₁) = true
    · exfalso; have := (isCascadeState_iff_casOffset x₁ d₁).mp hc; omega
    · simp at hc; exact hc
  rw [cascadeRun]
  simp only [hncas, Bool.false_eq_true, ↓reduceDIte, true_and]
  omega

theorem cascadeRun_closed_form_succ : ∀ (k x₁ d₁ : ℕ),
    casBase2X k d₁ ≤ 2 * x₁ →
    2 * x₁ < casBase2X (k + 1) d₁ →
    minA (casBeta (tauCasIter k d₁)) ≤ 2 * x₁ - casBase2X k d₁ →
    ∃ x_out : ℕ,
      cascadeRun (.D x₁ d₁) = some (.D x_out (tauCasIter (k + 1) d₁)) ∧
      2 * x_out + (casBase2X (k + 1) d₁ - 2 * x₁) = casOffset (tauCasIter (k + 1) d₁)
  | 0, x₁, d₁, hle, hlt, hmin => by
    rw [casBase2X_zero] at hle hmin
    rw [tauCasIter_zero] at hmin
    have hc : IsCascadeState (.D x₁ d₁) = true := (isCascadeState_iff_casOffset x₁ d₁).mpr hle
    obtain ⟨x₂, hstep, h2x₂⟩ := cascade_step_zero_underflow_eval hle hmin
    have hnn0 := casBase2X_sub_deltaA_ge_minA 0 d₁
    rw [casBase2X_zero] at hnn0
    rw [casBase2X_succ, casBase2X_zero] at hlt
    have hlt2 : 2 * x₂ < casBase2X 0 (tauCas d₁) := by
      rw [casBase2X_zero]; omega
    obtain ⟨hcr2, _⟩ := cascadeRun_closed_form_zero hlt2
    rw [tauCasIter_zero] at hcr2
    refine ⟨x₂, ?_, ?_⟩
    · rw [cascadeRun]
      simp only [hc, ↓reduceDIte]
      rw [hstep, tauCasIter_succ, tauCasIter_zero]
      exact hcr2
    · rw [casBase2X_succ, casBase2X_zero, tauCasIter_succ, tauCasIter_zero]
      omega
  | k + 1, x₁, d₁, hle, hlt, hmin => by
    have hnn1 := casBase2X_sub_deltaA_ge_minA k d₁
    have hnn2 := casBase2X_sub_deltaA_ge_minA (k + 1) d₁
    have hcas : casOffset d₁ ≤ 2 * x₁ := by
      rw [casBase2X_succ] at hle; omega
    have hc : IsCascadeState (.D x₁ d₁) = true := (isCascadeState_iff_casOffset x₁ d₁).mpr hcas
    have hno0 : minA (casBeta d₁) ≤ 2 * x₁ - casOffset d₁ := by
      rw [casBase2X_succ] at hle; omega
    obtain ⟨x₂, hstep, h2x₂⟩ := cascade_step_zero_underflow_eval hcas hno0
    have hle' : casBase2X k (tauCas d₁) ≤ 2 * x₂ := by
      rw [casBase2X_succ] at hle; omega
    have hlt' : 2 * x₂ < casBase2X (k + 1) (tauCas d₁) := by
      rw [casBase2X_succ (k + 1) d₁] at hlt; omega
    have hmin' : minA (casBeta (tauCasIter k (tauCas d₁))) ≤ 2 * x₂ - casBase2X k (tauCas d₁) := by
      rw [casBase2X_succ, tauCasIter_succ] at hmin
      have harg : 2 * x₂ - casBase2X k (tauCas d₁) =
          2 * x₁ - (casOffset d₁ + ((casBase2X k (tauCas d₁) : ℤ) - deltaA (casBeta d₁)).toNat) := by
        omega
      rw [harg]; exact hmin
    obtain ⟨x_out, hcr', heq'⟩ := cascadeRun_closed_form_succ k x₂ (tauCas d₁) hle' hlt' hmin'
    refine ⟨x_out, ?_, ?_⟩
    · rw [cascadeRun]
      simp only [hc, ↓reduceDIte]
      rw [hstep, tauCasIter_succ (k + 1) d₁]
      exact hcr'
    · rw [casBase2X_succ (k + 1) d₁, tauCasIter_succ (k + 1) d₁]
      omega

private theorem turnaround_step_zero_underflow_eval {x₀ d₀ : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hno0 : NoUnderflowAt (.D x₀ d₀)) :
    ∃ x₁ : ℕ,
      evenNext (.D x₀ d₀) = some (.D x₁ (turnInitD x₀ (d₀ % 2))) ∧
      (2 * x₁ : ℤ) =
        (d₀ : ℤ) - (eraFiberBase x₀ (d₀ % 2) 0 : ℤ) +
          casOffset (turnInitD x₀ (d₀ % 2)) := by
  have hturn_and : ¬ (d₀ % 2 = 1 ∧ 2 * x₀ ≥ d₀ + 5) ∧ ¬ (d₀ % 2 = 0 ∧ 2 * x₀ ≥ d₀ + 2) := by
    dsimp [IsCascadeState] at hturn
    rcases Nat.mod_two_eq_zero_or_one d₀ with hpar | hpar <;> simp [hpar] at hturn ⊢ <;> omega
  by_cases hshort : x₀ = 0 ∧ d₀ % 2 = 1
  · rcases hshort with ⟨rfl, hd1⟩
    refine ⟨(d₀ - 1) / 2, ?_, ?_⟩
    · dsimp [evenNext, turnInitD]
      simp [hd1]
    · dsimp [eraFiberBase, turnInitD]
      simp only [hd1, and_self, ↓reduceIte]
      omega
  · by_cases hd1 : d₀ % 2 = 1
    · have hx_ne : x₀ ≠ 0 := by omega
      have hmin0 : minA (2 * x₀ - 1) ≤ d₀ + 4 - 2 * x₀ := by
        unfold NoUnderflowAt at hno0; dsimp only at hno0; split_ifs at hno0 <;> omega
      obtain ⟨hdr, hnn, _⟩ := drainB_eq_of_ge_minA (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 hmin0
      set a' := (((d₀ + 4 - 2 * x₀ : ℕ) : ℤ) + deltaA (2 * x₀ - 1)).toNat
      have hpar_da := deltaA_parity (2 * x₀ - 1)
      have ha'_even : a' % 2 = 0 := by omega
      refine ⟨a' / 2, ?_, ?_⟩
      · dsimp [evenNext, drainBEven, turnInitD]
        split_ifs <;> try (exfalso; omega)
        rw [hdr]
        simp [Option.map_some]
      · dsimp [eraFiberBase, turnInitD]
        simp only [hd1, hx_ne, false_and, ↓reduceIte]
        have hm := turn_odd_pos_margin x₀ 0
        rw [casBase2X_zero] at hm
        omega
    · have hd0 : d₀ % 2 = 0 := by omega
      have hmin0 : minA (2 * x₀ + 1) ≤ d₀ + 1 - 2 * x₀ := by
        unfold NoUnderflowAt at hno0; dsimp only at hno0; split_ifs at hno0 <;> omega
      obtain ⟨hdr, hnn, _⟩ := drainB_eq_of_ge_minA (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 hmin0
      set a' := (((d₀ + 1 - 2 * x₀ : ℕ) : ℤ) + deltaA (2 * x₀ + 1)).toNat
      have hpar_da := deltaA_parity (2 * x₀ + 1)
      have ha'_even : a' % 2 = 0 := by omega
      refine ⟨a' / 2, ?_, ?_⟩
      · dsimp [evenNext, drainBEven, turnInitD]
        split_ifs <;> try (exfalso; omega)
        rw [hdr]
        simp [Option.map_some]
      · dsimp [eraFiberBase, turnInitD]
        simp only [hd0, show ¬ (0 = 1) by decide, and_false, ↓reduceIte]
        have hm := turn_even_pos_margin x₀ 0
        rw [casBase2X_zero] at hm
        omega

/-- **Theorem (`THM-ERA-CLOSED-FORM-ZERO`)**:
In the `r = 0` bucket (`d₀ < eraFiberBase x₀ (d₀ % 2) 0`), any non-underflowing Turnaround state
evaluates in closed form to `d₁ = tauCasIter 0 (turnInitD x₀ (d₀ % 2))` and
`2 * x₁ + (eraFiberBase x₀ (d₀ % 2) 0 - d₀) = casOffset d₁`. -/
theorem eraNext_closed_form_zero {x₀ d₀ : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hlt0 : d₀ < eraFiberBase x₀ (d₀ % 2) 0)
    (hno0 : NoUnderflowAt (.D x₀ d₀)) :
    ∃ x₁ : ℕ,
      eraNext (.D x₀ d₀) = some (.D x₁ (tauCasIter 0 (turnInitD x₀ (d₀ % 2)))) ∧
      2 * x₁ + (eraFiberBase x₀ (d₀ % 2) 0 - d₀) =
        casOffset (tauCasIter 0 (turnInitD x₀ (d₀ % 2))) := by
  obtain ⟨x₁, hstep0, h2x₁⟩ := turnaround_step_zero_underflow_eval hturn hno0
  have hlt_cas : 2 * x₁ < casBase2X 0 (turnInitD x₀ (d₀ % 2)) := by
    rw [casBase2X_zero]; omega
  obtain ⟨hcr, _⟩ := cascadeRun_closed_form_zero hlt_cas
  refine ⟨x₁, ?_, ?_⟩
  · unfold eraNext
    rw [hstep0]
    exact hcr
  · rw [tauCasIter_zero]
    omega

/-- **Theorem (`THM-ERA-CLOSED-FORM-SUCC`)**:
In the `r = k + 1` bucket (`eraFiberBase x₀ p k ≤ d₀ < eraFiberBase x₀ p (k + 1)`), whenever
`minA (eraFiberBeta x₀ p k) ≤ d₀ - eraFiberBase x₀ p k` (`p = d₀ % 2`), Turnaround and all `k + 1`
Cascade steps execute with zero underflow and evaluate in closed form to:
- `d₁ = tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2))`
- `2 * x₁ + (eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀) = casOffset d₁`. -/
theorem eraNext_closed_form_succ {x₀ d₀ k : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hle : eraFiberBase x₀ (d₀ % 2) k ≤ d₀)
    (hlt : d₀ < eraFiberBase x₀ (d₀ % 2) (k + 1))
    (hmin : minA (eraFiberBeta x₀ (d₀ % 2) k) ≤ d₀ - eraFiberBase x₀ (d₀ % 2) k) :
    ∃ x₁ : ℕ,
      eraNext (.D x₀ d₀) = some (.D x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2)))) ∧
      2 * x₁ + (eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀) =
        casOffset (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2))) := by
  have hturn_and : ¬ (d₀ % 2 = 1 ∧ 2 * x₀ ≥ d₀ + 5) ∧ ¬ (d₀ % 2 = 0 ∧ 2 * x₀ ≥ d₀ + 2) := by
    dsimp [IsCascadeState] at hturn
    rcases Nat.mod_two_eq_zero_or_one d₀ with hpar | hpar <;> simp [hpar] at hturn ⊢ <;> omega
  have h0_le_k : eraFiberBase x₀ (d₀ % 2) 0 ≤ eraFiberBase x₀ (d₀ % 2) k :=
    eraFiberBase_mono_le x₀ (Nat.mod_two_eq_zero_or_one d₀) (Nat.zero_le k)
  have hno0 : NoUnderflowAt (.D x₀ d₀) := by
    unfold NoUnderflowAt; dsimp only
    by_cases hshort : x₀ = 0 ∧ d₀ % 2 = 1
    · simp [hshort]
    · by_cases hd1 : d₀ % 2 = 1
      · have hx_ne : x₀ ≠ 0 := by omega
        have hlt_turn : ¬ (2 * x₀ ≥ d₀ + 5) := fun hge => hturn_and.1 ⟨hd1, hge⟩
        have hbase0 : eraFiberBase x₀ (d₀ % 2) 0 ≤ d₀ := Nat.le_trans h0_le_k hle
        dsimp [eraFiberBase] at hbase0
        simp only [hd1, hx_ne, false_and, ↓reduceIte] at hbase0
        have hm := turn_odd_pos_margin x₀ 0
        rw [casBase2X_zero] at hm
        simp only [hd1, hx_ne, false_and, true_and, hlt_turn, ↓reduceIte]
        omega
      · have hd0 : d₀ % 2 = 0 := by omega
        have hlt_turn : ¬ (2 * x₀ ≥ d₀ + 2) := fun hge => hturn_and.2 ⟨hd0, hge⟩
        have hbase0 : eraFiberBase x₀ (d₀ % 2) 0 ≤ d₀ := Nat.le_trans h0_le_k hle
        dsimp [eraFiberBase] at hbase0
        simp only [hd0, show ¬ (0 = 1) by decide, and_false, ↓reduceIte] at hbase0
        have hm := turn_even_pos_margin x₀ 0
        rw [casBase2X_zero] at hm
        simp only [hd0, show ¬ (0 = 1) by decide, and_false, false_and, hlt_turn, ↓reduceIte]
        omega
  obtain ⟨xu, hstep0, h2xu⟩ := turnaround_step_zero_underflow_eval hturn hno0
  have hrel : ∀ m : ℕ,
      (2 * xu : ℤ) - casBase2X m (turnInitD x₀ (d₀ % 2)) =
        (d₀ : ℤ) - eraFiberBase x₀ (d₀ % 2) m := by
    intro m
    dsimp [eraFiberBase, turnInitD] at h2xu ⊢
    split_ifs at h2xu ⊢ with hshort hd1
    · omega
    · have hm0 := turn_odd_pos_margin x₀ 0
      have hmm := turn_odd_pos_margin x₀ m
      rw [casBase2X_zero] at hm0
      omega
    · have hm0 := turn_even_pos_margin x₀ 0
      have hmm := turn_even_pos_margin x₀ m
      rw [casBase2X_zero] at hm0
      omega
  have hrel_k := hrel k
  have hrel_k1 := hrel (k + 1)
  have hcas_le : casBase2X k (turnInitD x₀ (d₀ % 2)) ≤ 2 * xu := by omega
  have hcas_lt : 2 * xu < casBase2X (k + 1) (turnInitD x₀ (d₀ % 2)) := by omega
  have hcas_min : minA (casBeta (tauCasIter k (turnInitD x₀ (d₀ % 2)))) ≤
      2 * xu - casBase2X k (turnInitD x₀ (d₀ % 2)) := by
    dsimp [eraFiberBeta] at hmin
    omega
  obtain ⟨x₁, hcr, heq1⟩ := cascadeRun_closed_form_succ k xu (turnInitD x₀ (d₀ % 2))
    hcas_le hcas_lt hcas_min
  refine ⟨x₁, ?_, ?_⟩
  · unfold eraNext
    rw [hstep0]
    exact hcr
  · omega

/-! ## 4. Exact 1D-Driven Backward Reconstruction & Branchwise Injectivity -/

private theorem cascadeRun_backward_reconstruction (xu : ℕ) : ∀ (du : ℕ) {x₁ d₁ : ℕ},
    2 * d₁ < 3 ^ (2 * x₁ + 2) + 3 →
    cascadeRun (.D xu du) = some (.D x₁ d₁) →
    ∃ k : ℕ,
      d₁ = tauCasIter k du ∧
      2 * x₁ < casOffset d₁ ∧
      2 * xu + (casOffset d₁ - 2 * x₁) = casBase2X k du := by
  induction xu using Nat.strong_induction_on with
  | h xu ih =>
    intro du x₁ d₁ hlt hcr
    rw [cascadeRun] at hcr
    by_cases hc : IsCascadeState (.D xu du) = true
    · simp only [hc, ↓reduceDIte] at hcr
      rcases hn : evenNext (.D xu du) with _ | ⟨x₂, d₂⟩
      · rw [hn] at hcr; cases hcr
      · rw [hn] at hcr
        dsimp only at hcr
        have hcas := (isCascadeState_iff_casOffset xu du).mp hc
        have hno : minA (casBeta du) ≤ 2 * xu - casOffset du := by
          by_contra hunder
          have hno_at : ¬ NoUnderflowAt (.D xu du) := by
            rw [noUnderflowAt_cascade_iff hcas]; exact hunder
          have h6 : 6 * x₂ + 6 ≤ d₂ := by
            have hstep_dr := hn
            rw [evenNext_cascade_eq_drainBEven hcas] at hstep_dr
            have hco := casOffset_even du
            have hbe := casBeta_even du
            exact (drainBEven_post_underflow_safe (by omega) (by omega) hstep_dr).1
          have hncas2 := isCascadeState_false_of_six_mul_le h6
          rw [cascadeRun] at hcr
          simp only [hncas2, Bool.false_eq_true, ↓reduceDIte, Option.some.injEq, EvenState.D.injEq] at hcr
          rcases hcr with ⟨rfl, rfl⟩
          have hexp := evenNext_underflow_exp_bound hno_at hn
          omega
        obtain ⟨x₂', hstep', h2x₂⟩ := cascade_step_zero_underflow_eval hcas hno
        rw [hn] at hstep'
        simp only [Option.some.injEq, EvenState.D.injEq] at hstep'
        rcases hstep' with ⟨rfl, hd₂_eq⟩
        subst hd₂_eq
        have hlt_x : x₂ < xu := evenNext_cascade_x_lt hc hn
        obtain ⟨k, hd₁_eq, hx₁_lt, hrec⟩ := ih x₂ hlt_x (tauCas du) hlt hcr
        have hnn := casBase2X_sub_deltaA_ge_minA k du
        refine ⟨k + 1, ?_, hx₁_lt, ?_⟩
        · rw [tauCasIter_succ]; exact hd₁_eq
        · rw [casBase2X_succ]
          omega
    · simp only [hc, Bool.false_eq_true, ↓reduceDIte, Option.some.injEq, EvenState.D.injEq] at hcr
      rcases hcr with ⟨rfl, rfl⟩
      have hlt_cas : 2 * xu < casOffset du := by
        by_contra hge
        exact hc ((isCascadeState_iff_casOffset xu du).mpr (by omega))
      refine ⟨0, rfl, hlt_cas, ?_⟩
      rw [casBase2X_zero]
      omega

/-- **Theorem (`THM-ERA-BACKWARD-RECONSTRUCTION`)**:
Whenever a Turnaround state `.D x₁ d₁` outside the thin exponential underflow strip
(`2 * d₁ < 3 ^ (2 * x₁ + 2) + 3`) is reached in one era from a Turnaround state `.D x₀ d₀`
(`eraNext (.D x₀ d₀) = some (.D x₁ d₁)`), there exists a cascade depth `r : ℕ` such that:
1. `d₁ = tauCasIter r (turnInitD x₀ (d₀ % 2))`,
2. `2 * x₁ < casOffset d₁` (strict Turnaround deficit), and
3. `d₀ + (casOffset d₁ - 2 * x₁) = eraFiberBase x₀ (d₀ % 2) r` (exact `ℕ`-linear reconstruction). -/
theorem eraNext_backward_reconstruction {x₀ d₀ x₁ d₁ : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hlt : 2 * d₁ < 3 ^ (2 * x₁ + 2) + 3)
    (hera : eraNext (.D x₀ d₀) = some (.D x₁ d₁)) :
    ∃ r : ℕ,
      d₁ = tauCasIter r (turnInitD x₀ (d₀ % 2)) ∧
      2 * x₁ < casOffset d₁ ∧
      d₀ + (casOffset d₁ - 2 * x₁) = eraFiberBase x₀ (d₀ % 2) r := by
  unfold eraNext at hera
  rcases hn0 : evenNext (.D x₀ d₀) with _ | ⟨xu, du⟩
  · rw [hn0] at hera; cases hera
  · rw [hn0] at hera
    dsimp only at hera
    have hno0 : NoUnderflowAt (.D x₀ d₀) := by
      by_contra hunder
      have h6 : 6 * xu + 6 ≤ du := by
        dsimp [NoUnderflowAt] at hunder
        dsimp [evenNext] at hn0
        split_ifs at hunder hn0
        · exact absurd trivial hunder
        all_goals exact (drainBEven_post_underflow_safe (by omega) (by omega) hn0).1
      have hncas := isCascadeState_false_of_six_mul_le h6
      rw [cascadeRun] at hera
      simp only [hncas, Bool.false_eq_true, ↓reduceDIte, Option.some.injEq, EvenState.D.injEq] at hera
      rcases hera with ⟨rfl, rfl⟩
      have hexp := evenNext_underflow_exp_bound hunder hn0
      omega
    obtain ⟨xu', hstep0, h2xu⟩ := turnaround_step_zero_underflow_eval hturn hno0
    rw [hn0] at hstep0
    simp only [Option.some.injEq, EvenState.D.injEq] at hstep0
    rcases hstep0 with ⟨rfl, hdu_eq⟩
    subst hdu_eq
    obtain ⟨r, hd₁_eq, hx₁_lt, hrec⟩ := cascadeRun_backward_reconstruction
      xu (turnInitD x₀ (d₀ % 2)) hlt hera
    refine ⟨r, hd₁_eq, hx₁_lt, ?_⟩
    dsimp [eraFiberBase, turnInitD] at h2xu hrec ⊢
    split_ifs at h2xu hrec ⊢ with hshort hd1
    · omega
    · have hm0 := turn_odd_pos_margin x₀ 0
      have hmr := turn_odd_pos_margin x₀ r
      rw [casBase2X_zero] at hm0
      omega
    · have hm0 := turn_even_pos_margin x₀ 0
      have hmr := turn_even_pos_margin x₀ r
      rw [casBase2X_zero] at hm0
      omega

/-- **Corollary (`COR-ERA-UNIQUE-PREIMAGE-AT-DEPTH-R`)**:
At any fixed cascade depth `r : ℕ`, the zero-underflow Era-Return Map is **globally injective** on
Turnaround states: if `(x₀, d₀)` and `(x₀', d₀')` both satisfy the `r`-depth Era-Return equations
for `(x₁, d₁)`, then `x₀ = x₀'` and `d₀ = d₀'`. -/
theorem eraNext_unique_preimage_of_r {r x₀ d₀ x₀' d₀' x₁ d₁ : ℕ}
    (hd₁ : d₁ = tauCasIter r (turnInitD x₀ (d₀ % 2)))
    (hd₁' : d₁ = tauCasIter r (turnInitD x₀' (d₀' % 2)))
    (_h2x : 2 * x₁ < casOffset d₁)
    (hrec : d₀ + (casOffset d₁ - 2 * x₁) = eraFiberBase x₀ (d₀ % 2) r)
    (hrec' : d₀' + (casOffset d₁ - 2 * x₁) = eraFiberBase x₀' (d₀' % 2) r) :
    x₀ = x₀' ∧ d₀ = d₀' := by
  have hinit := tauCasIter_injective r (hd₁.symm.trans hd₁')
  obtain ⟨hx_eq, hp_eq⟩ := turnInitD_injective
    (Nat.mod_two_eq_zero_or_one d₀) (Nat.mod_two_eq_zero_or_one d₀') hinit
  subst hx_eq
  rw [hp_eq] at hrec
  exact ⟨rfl, by omega⟩

end Holdout623
