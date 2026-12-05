import Holdout623.RecoveryAndBackward

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-!
# Phase 6B: Global `tauCas` Injectivity, Exact Parametric Era Halting Fibers & Era Garden-of-Eden Law

This module establishes the exact closed-form parametric fiber decomposition of `cascadeRun = none`
and `eraNext = none`, together with the global injectivity of `tauCas` and the Era Garden-of-Eden
preimage theorem:

1. **Global Injectivity of `tauCas` (`tauCas_injective`)**:
   `tauCas d = if d % 2 = 1 then psi (d + 3) + 5 else psi (d + 2) + 2` preserves parity and always
   evaluates `psi` on the *even* parity sector (`d + 3` when `d` is odd, `d + 2` when `d` is even).
   Hence `tauCas : ℕ → ℕ` is globally injective across all of `ℕ`, with `3 * d + 8 ≤ tauCas d`.
2. **Exact Cascade-Run Parametric Halting Fiber (`cascadeRun_eq_none_iff_fiber`)**:
   Defines `casBase2X k d` and proves that for *every* `(x₁, d₁) : ℕ × ℕ`,
   `cascadeRun (.D x₁ d₁) = none` holds **if and only if** there exists `k : ℕ` with
   `casBase2X k d₁ ≤ 2 * x₁` and
   `drainB (2 * x₁ - casBase2X k d₁) (casBeta (tauCasIter k d₁)) 0 = none`.
   Crucially, `casBase2X k d₁ ≤ 2 * x₁` *automatically* implies `NoUnderflowAt` at all earlier
   cascade steps `0, ..., k - 1`, and the fibers `[casBase2X k d₁, casBase2X k d₁ + minA ...)`
   are pairwise disjoint (`casBase2X_strict_gap`).
3. **Exact Era-Return Parametric Halting Fiber (`eraNext_eq_none_iff_fiber` &
   `isDoesNotHalt_target_iff_avoids_era_fibers`)**:
   Characterizes `eraNext (.D x₀ d₀) = none` on every Turnaround state `.D x₀ d₀` as a disjoint
   union of an immediate `r = 0` Turnaround fiber and pairwise-disjoint `k`-cascade fibers
   `[eraFiberBase x₀ (d₀ % 2) k, eraFiberBase ... + minA ...)`, lifting directly to an exact
   `IsDoesNotHalt target` equivalence.
4. **Era Garden-of-Eden Preimage Law (`eraNext_d_eq_tauCasIter_of_lt_pow3`)**:
   Every Turnaround state `.D x₁ d₁` outside the logarithmic underflow strip
   (`2 * d₁ < 3 ^ (2 * x₁ + 2) + 3`) reached via `eraNext (.D x₀ d₀) = some (.D x₁ d₁)` from a
   Turnaround state `.D x₀ d₀` must satisfy `d₁ = tauCasIter k (turnInitD x₀ (d₀ % 2))` for some
   `k : ℕ`. States failing this unary image condition are global Era Garden-of-Eden states.
-/

/-! ## 1. Global Injectivity & Expansion of `tauCas` -/

/-- Strict tripling lower bound `3 * d + 8 ≤ tauCas d` across all `d : ℕ`. -/
theorem tauCas_ge_three_mul (d : ℕ) : 3 * d + 8 ≤ tauCas d := by
  unfold tauCas psi
  split_ifs <;> omega

/-- **Theorem (`THM-TAUCAS-GLOBAL-INJECTIVE`)**:
The autonomous cascade `d`-recurrence `tauCas : ℕ → ℕ` is globally injective on all of `ℕ`. -/
theorem tauCas_injective {d₁ d₂ : ℕ} (h : tauCas d₁ = tauCas d₂) : d₁ = d₂ := by
  have hpar : d₁ % 2 = d₂ % 2 := by
    rw [← tauCas_parity d₁, ← tauCas_parity d₂, h]
  unfold tauCas at h
  by_cases hd₁ : d₁ % 2 = 1
  · have hd₂ : d₂ % 2 = 1 := by omega
    simp only [hd₁, hd₂, ↓reduceIte] at h
    have hinj := psi_injective_of_parity (b₁ := d₁ + 3) (b₂ := d₂ + 3) (by omega) (by omega)
    omega
  · have hd₂ : ¬ d₂ % 2 = 1 := by omega
    simp only [hd₁, hd₂, ↓reduceIte] at h
    have hinj := psi_injective_of_parity (b₁ := d₁ + 2) (b₂ := d₂ + 2) (by omega) (by omega)
    omega

/-- Explicit `k`-fold iterate of `tauCas` (`tauCasIter (k + 1) d = tauCasIter k (tauCas d)`). -/
def tauCasIter : ℕ → ℕ → ℕ
  | 0, d => d
  | k + 1, d => tauCasIter k (tauCas d)

/-- Iterated `tauCasIter k` is globally injective in `d` for every fixed `k : ℕ`. -/
theorem tauCasIter_injective (k : ℕ) : ∀ {d₁ d₂ : ℕ},
    tauCasIter k d₁ = tauCasIter k d₂ → d₁ = d₂ := by
  induction k with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro d₁ d₂ h
    exact tauCas_injective (ih h)

/-! ## 2. Exact Cascade-Run Parametric Halting Fibers (`casBase2X`) -/

/-- Even affine offset subtracted from `2 * x` upon entering a Cascade `drainB` call. -/
def casOffset (d : ℕ) : ℕ :=
  if d % 2 = 1 then d + 5 else d + 2

/-- Even `b`-parameter passed to `drainB` upon entering a Cascade step. -/
def casBeta (d : ℕ) : ℕ :=
  if d % 2 = 1 then d + 3 else d + 2

/-- Initial `d`-parameter passed to `drainB` upon entering a Cascade step. -/
def casDeltaInit (d : ℕ) : ℕ :=
  if d % 2 = 1 then 5 else 2

theorem casOffset_even (d : ℕ) : casOffset d % 2 = 0 := by
  unfold casOffset; split_ifs <;> omega

theorem casBeta_even (d : ℕ) : casBeta d % 2 = 0 := by
  unfold casBeta; split_ifs <;> omega

theorem casOffset_bounds (d : ℕ) : d + 2 ≤ casOffset d ∧ casOffset d ≤ d + 5 := by
  unfold casOffset; split_ifs <;> omega

theorem casBeta_bounds (d : ℕ) : d + 2 ≤ casBeta d ∧ casBeta d ≤ d + 3 := by
  unfold casBeta; split_ifs <;> omega

theorem isCascadeState_iff_casOffset (x d : ℕ) :
    IsCascadeState (.D x d) = true ↔ casOffset d ≤ 2 * x := by
  dsimp [IsCascadeState, casOffset]
  rcases Nat.mod_two_eq_zero_or_one d with hpar | hpar <;> simp [hpar]

/-- Exact base threshold on `2 * x₁` for `cascadeRun (.D x₁ d₁)` to reach Cascade step `k` with
zero preceding underflows. -/
def casBase2X : ℕ → ℕ → ℕ
  | 0, d => casOffset d
  | k + 1, d => casOffset d + ((casBase2X k (tauCas d) : ℤ) - deltaA (casBeta d)).toNat

@[simp] theorem casBase2X_zero (d : ℕ) : casBase2X 0 d = casOffset d := rfl

theorem casBase2X_succ (k d : ℕ) :
    casBase2X (k + 1) d = casOffset d + ((casBase2X k (tauCas d) : ℤ) - deltaA (casBeta d)).toNat :=
  rfl

@[simp] theorem tauCasIter_zero (d : ℕ) : tauCasIter 0 d = d := rfl

theorem tauCasIter_succ (k d : ℕ) : tauCasIter (k + 1) d = tauCasIter k (tauCas d) := rfl

theorem casBase2X_ge_offset : ∀ (k d : ℕ), casOffset d ≤ casBase2X k d
  | 0, _ => Nat.le_refl _
  | _ + 1, _ => Nat.le_add_right _ _

/-- Key positivity & no-underflow margin: `casBase2X k (tauCas d) - deltaA (casBeta d)` strictly
exceeds `minA (casBeta d)` by at least `d + 4` for every `k, d : ℕ`. -/
theorem casBase2X_sub_deltaA_ge_minA (k d : ℕ) :
    (minA (casBeta d) : ℤ) + (d : ℤ) + 4 ≤
      (casBase2X k (tauCas d) : ℤ) - deltaA (casBeta d) := by
  have h1 := casBase2X_ge_offset k (tauCas d)
  have h2 := (casOffset_bounds (tauCas d)).1
  have h3 := tauCas_ge_three_mul d
  have h4 := minA_le_self (casBeta d)
  have h5 := (deltaA_linear_bounds (casBeta d)).2
  have h6 := (casBeta_bounds d).2
  omega

theorem casBase2X_even : ∀ (k d : ℕ), casBase2X k d % 2 = 0
  | 0, d => casOffset_even d
  | k + 1, d => by
    rw [casBase2X_succ]
    have h0 := casOffset_even d
    have ih := casBase2X_even k (tauCas d)
    have hda := deltaA_parity (casBeta d)
    have hbe := casBeta_even d
    have hnn := casBase2X_sub_deltaA_ge_minA k d
    omega

/-- **Lemma (`LEM-CASBASE-STRICT-SEPARATION`)**:
Consecutive cascade fiber bases `casBase2X k d` and `casBase2X (k + 1) d` are separated by more
than the entire halting corridor width `minA (casBeta (tauCasIter k d)) + 4`. -/
theorem casBase2X_strict_gap : ∀ (k d : ℕ),
    casBase2X k d + minA (casBeta (tauCasIter k d)) + 4 ≤ casBase2X (k + 1) d
  | 0, d => by
    rw [casBase2X_succ, casBase2X_zero, tauCasIter_zero]
    have h := casBase2X_sub_deltaA_ge_minA 0 d
    omega
  | k + 1, d => by
    rw [casBase2X_succ (k + 1) d, casBase2X_succ k d, tauCasIter_succ]
    have ih := casBase2X_strict_gap k (tauCas d)
    have hnn1 := casBase2X_sub_deltaA_ge_minA k d
    have hnn2 := casBase2X_sub_deltaA_ge_minA (k + 1) d
    omega

theorem casBase2X_disjoint_lt {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (d : ℕ) :
    casBase2X k₁ d + minA (casBeta (tauCasIter k₁ d)) + 4 ≤ casBase2X k₂ d := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
    · exact casBase2X_strict_gap k₁ d
    · have h1 := ih hlt'
      have h2 := casBase2X_strict_gap k₂ d
      omega

private theorem evenNext_cascade_eq_drainBEven {x d : ℕ}
    (hcas : casOffset d ≤ 2 * x) :
    evenNext (.D x d) = drainBEven (2 * x - casOffset d) (casBeta d) (casDeltaInit d) := by
  dsimp [evenNext, casOffset, casBeta, casDeltaInit] at hcas ⊢
  split_ifs at hcas ⊢ <;> try (exfalso; omega)
  all_goals rfl

private theorem noUnderflowAt_cascade_iff {x d : ℕ}
    (hcas : casOffset d ≤ 2 * x) :
    NoUnderflowAt (.D x d) ↔ minA (casBeta d) ≤ 2 * x - casOffset d := by
  unfold NoUnderflowAt
  dsimp [casOffset, casBeta] at hcas ⊢
  split_ifs at hcas ⊢ <;> try (exfalso; omega)
  all_goals rfl

private theorem drainBEven_eq_none_iff_zero {α β δ : ℕ} :
    drainBEven α β δ = none ↔ drainB α β 0 = none := by
  unfold drainBEven
  rcases hdr : drainB α β δ with _ | ⟨a', d'⟩
  · simp [← drainB_eq_none_iff_zero α β δ, hdr]
  · simp [← drainB_eq_none_iff_zero α β δ, hdr]

private theorem cascade_step_zero_underflow_eval {x d : ℕ}
    (hcas : casOffset d ≤ 2 * x)
    (hno : minA (casBeta d) ≤ 2 * x - casOffset d) :
    ∃ x' : ℕ,
      evenNext (.D x d) = some (.D x' (tauCas d)) ∧
      (2 * x' : ℤ) = (2 * x - casOffset d : ℕ) + deltaA (casBeta d) := by
  rw [evenNext_cascade_eq_drainBEven hcas]
  unfold drainBEven
  obtain ⟨hdr, hnn, _⟩ := drainB_eq_of_ge_minA (casBeta d) (2 * x - casOffset d) (casDeltaInit d) hno
  rw [hdr]
  set a' := (((2 * x - casOffset d : ℕ) : ℤ) + deltaA (casBeta d)).toNat
  have hpar_da := deltaA_parity (casBeta d)
  have hbe := casBeta_even d
  have hco := casOffset_even d
  have ha'_even : a' % 2 = 0 := by omega
  refine ⟨a' / 2, ?_, by omega⟩
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq, true_and]
  dsimp [tauCas, casBeta, casDeltaInit]
  split_ifs <;> rfl

/-- **Theorem (`THM-CASCADERUN-HALT-FIBER-IFF`)**:
For *every* `(x₁, d₁) : ℕ × ℕ`, `cascadeRun (.D x₁ d₁) = none` holds **if and only if** there
exists `k : ℕ` such that `casBase2X k d₁ ≤ 2 * x₁` and
`drainB (2 * x₁ - casBase2X k d₁) (casBeta (tauCasIter k d₁)) 0 = none`. -/
theorem cascadeRun_eq_none_iff_fiber (x₁ d₁ : ℕ) :
    cascadeRun (.D x₁ d₁) = none ↔
      ∃ k : ℕ, casBase2X k d₁ ≤ 2 * x₁ ∧
        drainB (2 * x₁ - casBase2X k d₁) (casBeta (tauCasIter k d₁)) 0 = none := by
  constructor
  · revert d₁
    induction x₁ using Nat.strong_induction_on with
    | h x₁ ih =>
      intro d₁ hcr
      rcases cascadeRun_eq_none_imp_pure_zero_underflow (.D x₁ d₁) hcr with
        hnone | ⟨u', hc, hno, hstep, hcr'⟩
      · have hc : IsCascadeState (.D x₁ d₁) = true := by
          rw [cascadeRun] at hcr
          by_cases hct : IsCascadeState (.D x₁ d₁) = true
          · exact hct
          · simp [hct] at hcr
        have hcas := (isCascadeState_iff_casOffset x₁ d₁).mp hc
        rw [evenNext_cascade_eq_drainBEven hcas, drainBEven_eq_none_iff_zero] at hnone
        exact ⟨0, hcas, hnone⟩
      · rcases u' with ⟨x₂, d₂⟩
        have hlt_x : x₂ < x₁ := evenNext_cascade_x_lt hc hstep
        have hcas := (isCascadeState_iff_casOffset x₁ d₁).mp hc
        have hno' := (noUnderflowAt_cascade_iff hcas).mp hno
        obtain ⟨x₂', hstep', h2x₂⟩ := cascade_step_zero_underflow_eval hcas hno'
        rw [hstep] at hstep'
        simp only [Option.some.injEq, EvenState.D.injEq] at hstep'
        rcases hstep' with ⟨rfl, hd₂_eq⟩
        subst hd₂_eq
        obtain ⟨k, hk_le, hdr_none⟩ := ih x₂ hlt_x (tauCas d₁) hcr'
        have hnn := casBase2X_sub_deltaA_ge_minA k d₁
        refine ⟨k + 1, ?_, ?_⟩
        · rw [casBase2X_succ]; omega
        · rw [casBase2X_succ, tauCasIter_succ]
          have harg_eq : 2 * x₁ - (casOffset d₁ + ((casBase2X k (tauCas d₁) : ℤ) - deltaA (casBeta d₁)).toNat) =
              2 * x₂ - casBase2X k (tauCas d₁) := by omega
          rw [harg_eq]
          exact hdr_none
  · rintro ⟨k, hk_le, hdr_none⟩
    induction k generalizing x₁ d₁ with
    | zero =>
      rw [casBase2X_zero] at hk_le hdr_none
      rw [tauCasIter_zero] at hdr_none
      have hc : IsCascadeState (.D x₁ d₁) = true := (isCascadeState_iff_casOffset x₁ d₁).mpr hk_le
      have hnone : evenNext (.D x₁ d₁) = none := by
        rw [evenNext_cascade_eq_drainBEven hk_le, drainBEven_eq_none_iff_zero]
        exact hdr_none
      rw [cascadeRun]
      simp only [hc, ↓reduceDIte]
      rcases hn : evenNext (.D x₁ d₁) with _ | s'
      · rfl
      · rw [hnone] at hn; cases hn
    | succ k ih =>
      rw [casBase2X_succ] at hk_le hdr_none
      rw [tauCasIter_succ] at hdr_none
      have hnn := casBase2X_sub_deltaA_ge_minA k d₁
      have hcas : casOffset d₁ ≤ 2 * x₁ := by omega
      have hc : IsCascadeState (.D x₁ d₁) = true := (isCascadeState_iff_casOffset x₁ d₁).mpr hcas
      have hno : minA (casBeta d₁) ≤ 2 * x₁ - casOffset d₁ := by omega
      obtain ⟨x₂, hstep, h2x₂⟩ := cascade_step_zero_underflow_eval hcas hno
      have hk_le' : casBase2X k (tauCas d₁) ≤ 2 * x₂ := by omega
      have harg_eq : 2 * x₂ - casBase2X k (tauCas d₁) =
          2 * x₁ - (casOffset d₁ + ((casBase2X k (tauCas d₁) : ℤ) - deltaA (casBeta d₁)).toNat) := by omega
      rw [← harg_eq] at hdr_none
      have hcr' := ih x₂ (tauCas d₁) hk_le' hdr_none
      rw [cascadeRun]
      simp only [hc, ↓reduceDIte]
      rcases hn : evenNext (.D x₁ d₁) with _ | s'
      · rfl
      · rw [hstep] at hn; injection hn with hs'; subst hs'; exact hcr'

/-! ## 3. Exact Parametric 1-Era Halting Fibers (`eraFiberBase`, `eraNext_eq_none_iff_fiber`) -/

/-- Post-Turnaround initial `d`-value as a function of `(x₀, p)` where `p = d₀ % 2`. -/
def turnInitD (x₀ p : ℕ) : ℕ :=
  if x₀ = 0 ∧ p = 1 then 14
  else if p = 1 then psi (2 * x₀ - 1) + 3
  else psi (2 * x₀ + 1)

/-- Exact base threshold on `d₀` for a Turnaround state `.D x₀ d₀` (with `p = d₀ % 2`) to execute
one zero-underflow Turnaround plus `k` zero-underflow Cascade transitions and reach Cascade step `k`
(`r = k + 1` total cascade attempts). -/
def eraFiberBase (x₀ p k : ℕ) : ℕ :=
  if x₀ = 0 ∧ p = 1 then casBase2X k 14 + 1
  else if p = 1 then
    ((casBase2X k (psi (2 * x₀ - 1) + 3) : ℤ) + 2 * (x₀ : ℤ) - 4 - deltaA (2 * x₀ - 1)).toNat
  else
    ((casBase2X k (psi (2 * x₀ + 1)) : ℤ) + 2 * (x₀ : ℤ) - 1 - deltaA (2 * x₀ + 1)).toNat

/-- Cascade `b`-parameter at depth `k` (`r = k + 1`) for Turnaround seed `(x₀, p)`. -/
def eraFiberBeta (x₀ p k : ℕ) : ℕ :=
  casBeta (tauCasIter k (turnInitD x₀ p))

private theorem turn_odd_pos_margin (x₀ k : ℕ) :
    (minA (2 * x₀ - 1) : ℤ) + 4 ≤
      (casBase2X k (psi (2 * x₀ - 1) + 3) : ℤ) - deltaA (2 * x₀ - 1) := by
  have h1 := casBase2X_ge_offset k (psi (2 * x₀ - 1) + 3)
  have h2 := (casOffset_bounds (psi (2 * x₀ - 1) + 3)).1
  have h3 : 3 * (2 * x₀ - 1) ≤ psi (2 * x₀ - 1) := by unfold psi; omega
  have h4 := minA_le_self (2 * x₀ - 1)
  have h5 := (deltaA_linear_bounds (2 * x₀ - 1)).2
  omega

private theorem turn_even_pos_margin (x₀ k : ℕ) :
    (minA (2 * x₀ + 1) : ℤ) + 2 ≤
      (casBase2X k (psi (2 * x₀ + 1)) : ℤ) - deltaA (2 * x₀ + 1) := by
  have h1 := casBase2X_ge_offset k (psi (2 * x₀ + 1))
  have h2 := (casOffset_bounds (psi (2 * x₀ + 1))).1
  have h3 : 3 * (2 * x₀ + 1) ≤ psi (2 * x₀ + 1) := by unfold psi; omega
  have h4 := minA_le_self (2 * x₀ + 1)
  have h5 := (deltaA_linear_bounds (2 * x₀ + 1)).2
  omega

/-- **Theorem (`THM-ERAFIBER-STRICT-SEPARATION`)**:
For every fixed `(x₀, p)` with `p ∈ {0, 1}` and every `k₁ < k₂`, consecutive era halting fibers
are strictly disjoint and separated by at least `minA (eraFiberBeta x₀ p k₁) + 4`. -/
theorem eraFiberBase_disjoint_lt {x₀ p k₁ k₂ : ℕ} (hp : p = 0 ∨ p = 1) (hlt : k₁ < k₂) :
    eraFiberBase x₀ p k₁ + minA (eraFiberBeta x₀ p k₁) + 4 ≤ eraFiberBase x₀ p k₂ := by
  dsimp [eraFiberBase, eraFiberBeta, turnInitD]
  split_ifs with hshort hp1
  · have hgap := casBase2X_disjoint_lt hlt 14
    omega
  · have hgap := casBase2X_disjoint_lt hlt (psi (2 * x₀ - 1) + 3)
    have hm1 := turn_odd_pos_margin x₀ k₁
    have hm2 := turn_odd_pos_margin x₀ k₂
    omega
  · have hp0 : p = 0 := by omega
    have hgap := casBase2X_disjoint_lt hlt (psi (2 * x₀ + 1))
    have hm1 := turn_even_pos_margin x₀ k₁
    have hm2 := turn_even_pos_margin x₀ k₂
    omega

/-- **Theorem (`THM-ERA-HALT-FIBER-IFF`)**:
For *every* Turnaround state `.D x₀ d₀` (`IsCascadeState (.D x₀ d₀) = false`), `eraNext (.D x₀ d₀) = none`
holds **if and only if** either:
1. (`r = 0`, immediate Turnaround halt): `x₀ ≥ 1` and
   `drainB (if d₀ % 2 = 1 then d₀ + 4 - 2 * x₀ else d₀ + 1 - 2 * x₀)
           (if d₀ % 2 = 1 then 2 * x₀ - 1 else 2 * x₀ + 1) 0 = none`; or
2. (`r = k + 1 ≥ 1`, Cascade halt at depth `k`): there exists `k : ℕ` with
   `eraFiberBase x₀ (d₀ % 2) k ≤ d₀` and
   `drainB (d₀ - eraFiberBase x₀ (d₀ % 2) k) (eraFiberBeta x₀ (d₀ % 2) k) 0 = none`. -/
theorem eraNext_eq_none_iff_fiber {x₀ d₀ : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false) :
    eraNext (.D x₀ d₀) = none ↔
      (1 ≤ x₀ ∧
        drainB (if d₀ % 2 = 1 then d₀ + 4 - 2 * x₀ else d₀ + 1 - 2 * x₀)
               (if d₀ % 2 = 1 then 2 * x₀ - 1 else 2 * x₀ + 1) 0 = none) ∨
      ∃ k : ℕ, eraFiberBase x₀ (d₀ % 2) k ≤ d₀ ∧
        drainB (d₀ - eraFiberBase x₀ (d₀ % 2) k) (eraFiberBeta x₀ (d₀ % 2) k) 0 = none := by
  have hturn_and : ¬ (d₀ % 2 = 1 ∧ 2 * x₀ ≥ d₀ + 5) ∧ ¬ (d₀ % 2 = 0 ∧ 2 * x₀ ≥ d₀ + 2) := by
    dsimp [IsCascadeState] at hturn
    rcases Nat.mod_two_eq_zero_or_one d₀ with hpar | hpar <;> simp [hpar] at hturn ⊢ <;> omega
  constructor
  · intro hera
    rcases eraNext_eq_none_imp_noUnderflowAt hera with hnone0 | ⟨u₁, hno0, hstep0, hcr1⟩
    · left
      by_cases hd1 : d₀ % 2 = 1
      · rcases eq_or_ne x₀ 0 with rfl | hx_ne
        · simp [evenNext, hd1] at hnone0
        · have hn_eq : evenNext (.D x₀ d₀) = drainBEven (d₀ + 4 - 2 * x₀) (2 * x₀ - 1) 3 := by
            dsimp [evenNext]; split_ifs <;> try (exfalso; omega)
            rfl
          rw [hn_eq, drainBEven_eq_none_iff_zero] at hnone0
          simp only [hd1, ↓reduceIte]
          exact ⟨by omega, hnone0⟩
      · have hd0 : d₀ % 2 = 0 := by omega
        rcases eq_or_ne x₀ 0 with rfl | hx_ne
        · exfalso
          have hn_eq : evenNext (.D 0 d₀) = drainBEven (d₀ + 1) 1 0 := by
            dsimp [evenNext]; split_ifs <;> try (exfalso; omega)
            rfl
          rw [hn_eq, drainBEven_eq_none_iff_zero, drainB_succ_one_zero d₀] at hnone0
          cases hnone0
        · have hn_eq : evenNext (.D x₀ d₀) = drainBEven (d₀ + 1 - 2 * x₀) (2 * x₀ + 1) 0 := by
            dsimp [evenNext]; split_ifs <;> try (exfalso; omega)
            rfl
          rw [hn_eq, drainBEven_eq_none_iff_zero] at hnone0
          simp only [hd1, ↓reduceIte]
          exact ⟨by omega, hnone0⟩
    · right
      rcases u₁ with ⟨x₁, d₁⟩
      obtain ⟨k, hk_le, hdr_none⟩ := (cascadeRun_eq_none_iff_fiber x₁ d₁).mp hcr1
      by_cases hshort : x₀ = 0 ∧ d₀ % 2 = 1
      · rcases hshort with ⟨rfl, hd1⟩
        dsimp [evenNext] at hstep0
        simp only [hd1, and_self, ↓reduceIte, Option.some.injEq, EvenState.D.injEq] at hstep0
        rcases hstep0 with ⟨rfl, rfl⟩
        refine ⟨k, ?_, ?_⟩
        · dsimp [eraFiberBase]; simp only [hd1, and_self, ↓reduceIte]
          have h2 : 2 * ((d₀ - 1) / 2) = d₀ - 1 := by omega
          omega
        · dsimp [eraFiberBase, eraFiberBeta, turnInitD]
          simp only [hd1, and_self, ↓reduceIte]
          have h2 : 2 * ((d₀ - 1) / 2) = d₀ - 1 := by omega
          have hsub : d₀ - (casBase2X k 14 + 1) = 2 * ((d₀ - 1) / 2) - casBase2X k 14 := by omega
          rw [hsub]; exact hdr_none
      · by_cases hd1 : d₀ % 2 = 1
        · have hx₀ : 1 ≤ x₀ := by omega
          have hno' : minA (2 * x₀ - 1) ≤ d₀ + 4 - 2 * x₀ := by
            unfold NoUnderflowAt at hno0; dsimp only at hno0
            split_ifs at hno0 <;> omega
          obtain ⟨hdr0, hnn0, _⟩ := drainB_eq_of_ge_minA (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 hno'
          have hstep0' : evenNext (.D x₀ d₀) =
              some (.D ((((d₀ + 4 - 2 * x₀ : ℕ) : ℤ) + deltaA (2 * x₀ - 1)).toNat / 2) (psi (2 * x₀ - 1) + 3)) := by
            dsimp [evenNext, drainBEven]
            split_ifs <;> try (exfalso; omega)
            rw [hdr0]; rfl
          rw [hstep0] at hstep0'
          simp only [Option.some.injEq, EvenState.D.injEq] at hstep0'
          rcases hstep0' with ⟨hx₁_eq, hd₁_eq⟩
          subst hd₁_eq
          have hpar_da := deltaA_parity (2 * x₀ - 1)
          have h2x₁ : (2 * x₁ : ℤ) = (d₀ + 4 - 2 * x₀ : ℕ) + deltaA (2 * x₀ - 1) := by omega
          have hmarg := turn_odd_pos_margin x₀ k
          have h2le : 2 * x₀ ≤ d₀ + 3 := by omega
          refine ⟨k, ?_, ?_⟩
          · dsimp [eraFiberBase]; simp only [hd1, ↓reduceIte, show ¬ (x₀ = 0) by omega, false_and]
            omega
          · dsimp [eraFiberBase, eraFiberBeta, turnInitD]
            simp only [hd1, ↓reduceIte, show ¬ (x₀ = 0) by omega, false_and]
            have hsub : d₀ - ((casBase2X k (psi (2 * x₀ - 1) + 3) : ℤ) + 2 * (x₀ : ℤ) - 4 - deltaA (2 * x₀ - 1)).toNat =
                2 * x₁ - casBase2X k (psi (2 * x₀ - 1) + 3) := by omega
            rw [hsub]; exact hdr_none
        · have hd0 : d₀ % 2 = 0 := by omega
          have hno' : minA (2 * x₀ + 1) ≤ d₀ + 1 - 2 * x₀ := by
            unfold NoUnderflowAt at hno0; dsimp only at hno0
            split_ifs at hno0 <;> omega
          obtain ⟨hdr0, hnn0, _⟩ := drainB_eq_of_ge_minA (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 hno'
          have hstep0' : evenNext (.D x₀ d₀) =
              some (.D ((((d₀ + 1 - 2 * x₀ : ℕ) : ℤ) + deltaA (2 * x₀ + 1)).toNat / 2) (psi (2 * x₀ + 1))) := by
            dsimp [evenNext, drainBEven]
            split_ifs <;> try (exfalso; omega)
            rw [hdr0]; simp
          rw [hstep0] at hstep0'
          simp only [Option.some.injEq, EvenState.D.injEq] at hstep0'
          rcases hstep0' with ⟨hx₁_eq, hd₁_eq⟩
          subst hd₁_eq
          have hpar_da := deltaA_parity (2 * x₀ + 1)
          have h2x₁ : (2 * x₁ : ℤ) = (d₀ + 1 - 2 * x₀ : ℕ) + deltaA (2 * x₀ + 1) := by omega
          have hmarg := turn_even_pos_margin x₀ k
          have h2le : 2 * x₀ ≤ d₀ := by omega
          refine ⟨k, ?_, ?_⟩
          · dsimp [eraFiberBase]; simp only [hd0, show ¬ (0 = 1) by decide, and_false, ↓reduceIte]
            omega
          · dsimp [eraFiberBase, eraFiberBeta, turnInitD]
            simp only [hd0, show ¬ (0 = 1) by decide, and_false, ↓reduceIte]
            have hsub : d₀ - ((casBase2X k (psi (2 * x₀ + 1)) : ℤ) + 2 * (x₀ : ℤ) - 1 - deltaA (2 * x₀ + 1)).toNat =
                2 * x₁ - casBase2X k (psi (2 * x₀ + 1)) := by omega
            rw [hsub]; exact hdr_none
  · rintro (⟨hx₀, hdr0⟩ | ⟨k, hk_le, hdr_k⟩)
    · have hnone0 : evenNext (.D x₀ d₀) = none := by
        by_cases hd1 : d₀ % 2 = 1
        · simp only [hd1, ↓reduceIte] at hdr0
          have hn_eq : evenNext (.D x₀ d₀) = drainBEven (d₀ + 4 - 2 * x₀) (2 * x₀ - 1) 3 := by
            dsimp [evenNext]; split_ifs <;> try (exfalso; omega)
            rfl
          rw [hn_eq]; exact drainBEven_eq_none_iff_zero.mpr hdr0
        · simp only [hd1, ↓reduceIte] at hdr0
          have hn_eq : evenNext (.D x₀ d₀) = drainBEven (d₀ + 1 - 2 * x₀) (2 * x₀ + 1) 0 := by
            dsimp [evenNext]; split_ifs <;> try (exfalso; omega)
            rfl
          rw [hn_eq]; exact drainBEven_eq_none_iff_zero.mpr hdr0
      unfold eraNext
      rw [hnone0]
    · by_cases hshort : x₀ = 0 ∧ d₀ % 2 = 1
      · rcases hshort with ⟨rfl, hd1⟩
        dsimp [eraFiberBase, eraFiberBeta, turnInitD] at hk_le hdr_k
        simp only [hd1, and_self, ↓reduceIte] at hk_le hdr_k
        have hstep0 : evenNext (.D 0 d₀) = some (.D ((d₀ - 1) / 2) 14) := by
          simp [evenNext, hd1]
        have h2 : 2 * ((d₀ - 1) / 2) = d₀ - 1 := by omega
        have hsub : 2 * ((d₀ - 1) / 2) - casBase2X k 14 = d₀ - (casBase2X k 14 + 1) := by omega
        have hcr : cascadeRun (.D ((d₀ - 1) / 2) 14) = none :=
          (cascadeRun_eq_none_iff_fiber ((d₀ - 1) / 2) 14).mpr ⟨k, by omega, by rw [hsub]; exact hdr_k⟩
        unfold eraNext
        rw [hstep0]
        exact hcr
      · by_cases hd1 : d₀ % 2 = 1
        · have hx₀ : 1 ≤ x₀ := by omega
          dsimp [eraFiberBase, eraFiberBeta, turnInitD] at hk_le hdr_k
          simp only [hd1, ↓reduceIte, show ¬ (x₀ = 0) by omega, false_and] at hk_le hdr_k
          have hmarg := turn_odd_pos_margin x₀ k
          have hno' : minA (2 * x₀ - 1) ≤ d₀ + 4 - 2 * x₀ := by omega
          obtain ⟨hdr0, hnn0, _⟩ := drainB_eq_of_ge_minA (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 hno'
          set a₁ := (((d₀ + 4 - 2 * x₀ : ℕ) : ℤ) + deltaA (2 * x₀ - 1)).toNat
          have hstep0 : evenNext (.D x₀ d₀) = some (.D (a₁ / 2) (psi (2 * x₀ - 1) + 3)) := by
            dsimp [evenNext, drainBEven]
            split_ifs <;> try (exfalso; omega)
            rw [hdr0]; rfl
          have hpar_da := deltaA_parity (2 * x₀ - 1)
          have h2a₁ : 2 * (a₁ / 2) = a₁ := by omega
          have hcr : cascadeRun (.D (a₁ / 2) (psi (2 * x₀ - 1) + 3)) = none := by
            apply (cascadeRun_eq_none_iff_fiber (a₁ / 2) (psi (2 * x₀ - 1) + 3)).mpr
            refine ⟨k, by omega, ?_⟩
            have hsub : 2 * (a₁ / 2) - casBase2X k (psi (2 * x₀ - 1) + 3) =
                d₀ - ((casBase2X k (psi (2 * x₀ - 1) + 3) : ℤ) + 2 * (x₀ : ℤ) - 4 - deltaA (2 * x₀ - 1)).toNat := by omega
            rw [hsub]; exact hdr_k
          unfold eraNext
          rw [hstep0]
          exact hcr
        · have hd0 : d₀ % 2 = 0 := by omega
          dsimp [eraFiberBase, eraFiberBeta, turnInitD] at hk_le hdr_k
          simp only [hd0, show ¬ (0 = 1) by decide, and_false, ↓reduceIte] at hk_le hdr_k
          have hmarg := turn_even_pos_margin x₀ k
          have hno' : minA (2 * x₀ + 1) ≤ d₀ + 1 - 2 * x₀ := by omega
          obtain ⟨hdr0, hnn0, _⟩ := drainB_eq_of_ge_minA (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 hno'
          set a₁ := (((d₀ + 1 - 2 * x₀ : ℕ) : ℤ) + deltaA (2 * x₀ + 1)).toNat
          have hstep0 : evenNext (.D x₀ d₀) = some (.D (a₁ / 2) (psi (2 * x₀ + 1))) := by
            dsimp [evenNext, drainBEven]
            split_ifs <;> try (exfalso; omega)
            rw [hdr0]; simp
          have hpar_da := deltaA_parity (2 * x₀ + 1)
          have h2a₁ : 2 * (a₁ / 2) = a₁ := by omega
          have hcr : cascadeRun (.D (a₁ / 2) (psi (2 * x₀ + 1))) = none := by
            apply (cascadeRun_eq_none_iff_fiber (a₁ / 2) (psi (2 * x₀ + 1))).mpr
            refine ⟨k, by omega, ?_⟩
            have hsub : 2 * (a₁ / 2) - casBase2X k (psi (2 * x₀ + 1)) =
                d₀ - ((casBase2X k (psi (2 * x₀ + 1)) : ℤ) + 2 * (x₀ : ℤ) - 1 - deltaA (2 * x₀ + 1)).toNat := by omega
            rw [hsub]; exact hdr_k
          unfold eraNext
          rw [hstep0]
          exact hcr

/-! ## 4. Era Garden-of-Eden Preimage Law Outside the Exponential Underflow Strip -/

private theorem cascadeRun_d_eq_tauCasIter_of_lt_pow3 : ∀ (u : EvenState) {x₁ d₁ : ℕ},
    2 * d₁ < 3 ^ (2 * x₁ + 2) + 3 →
    cascadeRun u = some (.D x₁ d₁) →
    ∃ k : ℕ, d₁ = tauCasIter k (match u with | .D _ du => du) := by
  intro u
  induction hX : evenX u using Nat.strong_induction_on generalizing u with
  | h m ih =>
    intro x₁ d₁ hlt_pow hcr
    rcases u with ⟨xu, du⟩
    rw [cascadeRun] at hcr
    by_cases hc : IsCascadeState (.D xu du) = true
    · simp only [hc, ↓reduceDIte] at hcr
      rcases hn : evenNext (.D xu du) with _ | u'
      · rw [hn] at hcr; cases hcr
      · rw [hn] at hcr
        dsimp only at hcr
        rcases u' with ⟨xu', du'⟩
        have hno_u : NoUnderflowAt (.D xu du) := by
          by_contra hunder
          have h6 : 6 * xu' + 6 ≤ du' := by
            dsimp [NoUnderflowAt] at hunder
            dsimp [evenNext] at hn
            split_ifs at hunder hn
            · exact absurd trivial hunder
            all_goals exact (drainBEven_post_underflow_safe (by omega) (by omega) hn).1
          have hncas := isCascadeState_false_of_six_mul_le h6
          rw [cascadeRun] at hcr
          simp only [hncas, Bool.false_eq_true, ↓reduceDIte, Option.some.injEq, EvenState.D.injEq] at hcr
          rcases hcr with ⟨rfl, rfl⟩
          have hexp := evenNext_underflow_exp_bound hunder hn
          omega
        have hcas := (isCascadeState_iff_casOffset xu du).mp hc
        have hno' := (noUnderflowAt_cascade_iff hcas).mp hno_u
        obtain ⟨xu'', hstep', _⟩ := cascade_step_zero_underflow_eval hcas hno'
        rw [hn] at hstep'
        simp only [Option.some.injEq, EvenState.D.injEq] at hstep'
        rcases hstep' with ⟨rfl, hdu'_eq⟩
        subst hdu'_eq
        have hlt_m : evenX (.D xu' (tauCas du)) < m := by
          rw [← hX]; exact evenNext_cascade_x_lt hc hn
        obtain ⟨k, hk_eq⟩ := ih (evenX (.D xu' (tauCas du))) hlt_m (.D xu' (tauCas du)) rfl hlt_pow hcr
        exact ⟨k + 1, hk_eq⟩
    · have hcf : IsCascadeState (.D xu du) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceDIte, Option.some.injEq, EvenState.D.injEq] at hcr
      rcases hcr with ⟨rfl, rfl⟩
      exact ⟨0, rfl⟩

/-- **Theorem (`THM-ERA-GARDEN-OF-EDEN-PREIMAGE-LAW`)**:
Whenever a Turnaround state `.D x₁ d₁` outside the logarithmic underflow strip
(`2 * d₁ < 3 ^ (2 * x₁ + 2) + 3`) is reached in one era from a Turnaround state `.D x₀ d₀`
(`eraNext (.D x₀ d₀) = some (.D x₁ d₁)`), its `d`-coordinate **must** belong to the unary image
`d₁ = tauCasIter k (turnInitD x₀ (d₀ % 2))` for some `k : ℕ`. -/
theorem eraNext_d_eq_tauCasIter_of_lt_pow3 {x₀ d₀ x₁ d₁ : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hlt : 2 * d₁ < 3 ^ (2 * x₁ + 2) + 3)
    (hera : eraNext (.D x₀ d₀) = some (.D x₁ d₁)) :
    ∃ k : ℕ, d₁ = tauCasIter k (turnInitD x₀ (d₀ % 2)) := by
  have hturn_and : ¬ (d₀ % 2 = 1 ∧ 2 * x₀ ≥ d₀ + 5) ∧ ¬ (d₀ % 2 = 0 ∧ 2 * x₀ ≥ d₀ + 2) := by
    dsimp [IsCascadeState] at hturn
    rcases Nat.mod_two_eq_zero_or_one d₀ with hpar | hpar <;> simp [hpar] at hturn ⊢ <;> omega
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
    obtain ⟨k, hk_eq⟩ := cascadeRun_d_eq_tauCasIter_of_lt_pow3 (.D xu du) hlt hera
    refine ⟨k, ?_⟩
    rw [hk_eq]
    congr 1
    by_cases hshort : x₀ = 0 ∧ d₀ % 2 = 1
    · rcases hshort with ⟨rfl, hd1⟩
      dsimp [evenNext] at hn0
      simp only [hd1, and_self, ↓reduceIte, Option.some.injEq, EvenState.D.injEq] at hn0
      dsimp [turnInitD]; simp [hd1, hn0.2]
    · by_cases hd1 : d₀ % 2 = 1
      · have hno' : minA (2 * x₀ - 1) ≤ d₀ + 4 - 2 * x₀ := by
          unfold NoUnderflowAt at hno0; dsimp only at hno0; split_ifs at hno0 <;> omega
        obtain ⟨hdr0, _, _⟩ := drainB_eq_of_ge_minA (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 hno'
        dsimp [evenNext, drainBEven] at hn0
        split_ifs at hn0 <;> try (exfalso; omega)
        rw [hdr0] at hn0
        simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn0
        dsimp [turnInitD]
        simp [hd1, show ¬ (x₀ = 0) by omega, hn0.2]
      · have hd0 : d₀ % 2 = 0 := by omega
        have hno' : minA (2 * x₀ + 1) ≤ d₀ + 1 - 2 * x₀ := by
          unfold NoUnderflowAt at hno0; dsimp only at hno0; split_ifs at hno0 <;> omega
        obtain ⟨hdr0, _, _⟩ := drainB_eq_of_ge_minA (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 hno'
        dsimp [evenNext, drainBEven] at hn0
        split_ifs at hn0 <;> try (exfalso; omega)
        rw [hdr0] at hn0
        simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn0
        dsimp [turnInitD]
        simp only [hd0, show ¬ (0 = 1) by decide, and_false, ↓reduceIte]
        omega

private theorem not_collatzHalts_iff_forall_reachesStar {S : Type*} (stepFn : S → Option S) (s₀ : S) :
    ¬ CollatzHalts stepFn s₀ ↔ ∀ s : S, CollatzReachesStar stepFn s₀ s → stepFn s ≠ none := by
  constructor
  · rintro hnon s ⟨n, hn⟩ hnone
    apply hnon
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    unfold CollatzReachesIn at hn
    rw [hn, Option.bind_some, hnone]
    rfl
  · intro havoid ⟨n, hn⟩
    induction n with
    | zero => simp at hn
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hn
      rcases hprev : (Option.bind · stepFn)^[n] (some s₀) with _ | s
      · exact ih (by simp [hprev])
      · rw [hprev, Option.bind_some, Option.isNone_iff_eq_none] at hn
        exact havoid s ⟨n, hprev⟩ hn

/-- Every state reachable from `evenStart = .D 0 7` under `eraNext` lies in the Turnaround cone
(`IsCascadeState = false`). -/
theorem eraNext_reaches_turnaround {s : EvenState}
    (hreach : CollatzReachesStar eraNext evenStart s) :
    IsCascadeState s = false := by
  rcases hreach with ⟨n, hn⟩
  cases n with
  | zero =>
    unfold CollatzReachesIn at hn
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hn
    subst hn
    rfl
  | succ n =>
    unfold CollatzReachesIn at hn
    rw [Function.iterate_succ_apply'] at hn
    rcases hprev : (Option.bind · eraNext)^[n] (some evenStart) with _ | prev
    · rw [hprev, Option.bind_none] at hn; cases hn
    · rw [hprev, Option.bind_some] at hn
      exact eraNext_lands_in_turnaround hn

/-- **Machine-Level Theorem (`THM-TARGET-NONHALT-IFF-AVOIDS-ERA-FIBERS`)**:
`IsDoesNotHalt target` holds **if and only if** every Turnaround state `.D x₀ d₀` reachable from
`evenStart = .D 0 7` under `eraNext` avoids the immediate `r = 0` Turnaround halting fiber and
every `eraFiberBase x₀ (d₀ % 2) k` Cascade halting fiber! -/
theorem isDoesNotHalt_target_iff_avoids_era_fibers :
    IsDoesNotHalt target ↔
      ∀ x₀ d₀ : ℕ, CollatzReachesStar eraNext evenStart (.D x₀ d₀) →
        (1 ≤ x₀ →
          drainB (if d₀ % 2 = 1 then d₀ + 4 - 2 * x₀ else d₀ + 1 - 2 * x₀)
                 (if d₀ % 2 = 1 then 2 * x₀ - 1 else 2 * x₀ + 1) 0 ≠ none) ∧
        (∀ k : ℕ, eraFiberBase x₀ (d₀ % 2) k ≤ d₀ →
          drainB (d₀ - eraFiberBase x₀ (d₀ % 2) k) (eraFiberBeta x₀ (d₀ % 2) k) 0 ≠ none) := by
  rw [isDoesNotHalt_iff_era_acceleration, not_collatzHalts_iff_forall_reachesStar]
  constructor
  · intro hnon x₀ d₀ hreach
    have hturn := eraNext_reaches_turnaround hreach
    have hne : eraNext (.D x₀ d₀) ≠ none := hnon (.D x₀ d₀) hreach
    rw [ne_eq, eraNext_eq_none_iff_fiber hturn] at hne
    push Not at hne
    exact hne
  · intro havoid s hreach hnone
    rcases s with ⟨x₀, d₀⟩
    have hturn := eraNext_reaches_turnaround hreach
    have hcond := havoid x₀ d₀ hreach
    rcases (eraNext_eq_none_iff_fiber hturn).mp hnone with ⟨hx₀, hdr0⟩ | ⟨k, hk_le, hdr_k⟩
    · exact hcond.1 hx₀ hdr0
    · exact hcond.2 k hk_le hdr_k

/-- Sibling #568 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`) shares the exact same era-fiber
avoidance characterization as Holdout #623. -/
theorem isDoesNotHalt_568_iff_avoids_era_fibers :
    IsDoesNotHalt target568 ↔
      ∀ x₀ d₀ : ℕ, CollatzReachesStar eraNext evenStart (.D x₀ d₀) →
        (1 ≤ x₀ →
          drainB (if d₀ % 2 = 1 then d₀ + 4 - 2 * x₀ else d₀ + 1 - 2 * x₀)
                 (if d₀ % 2 = 1 then 2 * x₀ - 1 else 2 * x₀ + 1) 0 ≠ none) ∧
        (∀ k : ℕ, eraFiberBase x₀ (d₀ % 2) k ≤ d₀ →
          drainB (d₀ - eraFiberBase x₀ (d₀ % 2) k) (eraFiberBeta x₀ (d₀ % 2) k) 0 ≠ none) :=
  isDoesNotHalt_568_iff_623.trans isDoesNotHalt_target_iff_avoids_era_fibers

end Holdout623
