import Holdout623.EraReturnMap

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-!
# Phase 7B/7C: Diagonalized `(dTilde, turnGap)` Coordinates, Harmless-Underflow Reset Parity Law,
# Two-Sided Threshold Separation & Base-3 Piecewise-Möbius Perron–Frobenius Eigenfunction

This module establishes four structural pillars on top of the closed-form Era-Return Map:

1. **Diagonalized `dTilde` & Unified Euclidean `(u, v, p)` Coordinates**:
   Defining `dTilde d := d + 4 + 3 * (d % 2)` satisfies `casOffset d + 2 = dTilde d`, diagonalizes
   the cascade recurrence into the parity-free form
   `dTilde (tauCas d) = 3 * dTilde d + theta (casBeta d)`,
   makes Turnaround initialization 100% parity-independent via
   `dTilde (turnInitD (u + p) p) = 6 * u + 10 + theta (2 * u + 1)`,
   and unifies the Cascade/Turnaround boundary into `casBeta d / 2 ≤ u` (`u = x - d % 2`).

2. **Unified `turnGap` Dynamics & Universal Zero-Underflow vs Harmless-Underflow Parity Laws**:
   Defining `turnGap x d := casOffset d - 2 * x` turns the Era-Return `x`-update across all `r ≥ 0`
   into `turnGap x₁ d₁ = eraFiberBase x₀ (d₀ % 2) r - d₀` with universal parity alternation
   `d₁ % 2 = 1 - d₀ % 2` (extending `eraNext_turnaround_parity_flip` even to `.D 0 (2 * k + 1)`).
   Conversely, across *arbitrary* harmless underflows in `drainB`, output parity obeys the exact
   reset-counting law `d' % 2 = (d + b + drainBResets a b) % 2`.

3. **Two-Sided Diophantine Threshold Separation Criterion
   (`isDoesNotHalt_of_two_sided_fiber_separation`)**:
   Reduces global zero-underflow survival across all eras `t ≥ 0` to a single two-sided threshold
   distance condition around `eraFiberBase x_t (d_t % 2) k`: staying at least `minA` *above* the
   bucket floor prevents immediate Era-`t` Cascade underflows, while staying at least
   `turnReserveMinA + 1` *below* the bucket ceiling prevents next-era (`r_{t+1} = 0`) Turnaround
   underflows.

4. **Base-3 Piecewise-Möbius Era Skeleton & Exact Perron–Frobenius Eigenfunction**:
   Identifies the true projective `d → ∞` Poincaré return map on `ρ = 2 * x / casOffset d ∈ (0, 1]`
   as the base-3 piecewise-Möbius continued-fraction map with branch denominators
   `base3GaussDenom r = (3 ^ (r + 1) - 1) / 2` and proves by exact rational telescoping that
   `base3GaussDensity ρ = 1 / ((1 + ρ) * (1 + 2 * ρ))` satisfies the finite-sum Perron–Frobenius
   identity across all `N : ℕ`.
-/

/-! ## 1. Diagonalized `dTilde` & Unified Euclidean `(u, v, p)` Coordinates -/

/-- Affine-diagonalized `d`-coordinate `d + 4 + 3 * (d % 2)` (always even, `≥ 4`). -/
def dTilde (d : ℕ) : ℕ :=
  d + 4 + 3 * (d % 2)

theorem dTilde_even (d : ℕ) : dTilde d % 2 = 0 := by
  unfold dTilde
  omega

/-- Exact identity `casOffset d + 2 = dTilde d` holding uniformly across both parities of `d`. -/
theorem casOffset_add_two_eq_dTilde (d : ℕ) : casOffset d + 2 = dTilde d := by
  unfold casOffset dTilde
  split_ifs <;> omega

theorem casBeta_add_eq_dTilde (d : ℕ) : casBeta d + 2 + 2 * (d % 2) = dTilde d := by
  unfold casBeta dTilde
  split_ifs <;> omega

/-- **Theorem (`THM-DTILDE-TAUCAS-DIAGONALIZATION`)**:
In the `dTilde` coordinate, the parity-split constants (`+ 8` vs `+ 14`) of `tauCas` vanish
completely: `dTilde (tauCas d) = 3 * dTilde d + theta (casBeta d)` for every `d : ℕ`. -/
theorem dTilde_tauCas (d : ℕ) :
    dTilde (tauCas d) = 3 * dTilde d + theta (casBeta d) := by
  have hpar := tauCas_parity d
  unfold dTilde
  rw [hpar]
  unfold tauCas casBeta psi
  split_ifs <;> omega

/-- **Theorem (`THM-DTILDE-TURNINITD-PARITY-FREE`)**:
In Euclidean shift coordinates `x = u + p` (`p ∈ {0, 1}`), Turnaround `dTilde` initialization is
100% independent of the parity `p`:
`dTilde (turnInitD (u + p) p) = 6 * u + 10 + theta (2 * u + 1)` for all `u : ℕ`. -/
theorem dTilde_turnInitD (u : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 1) :
    dTilde (turnInitD (u + p) p) = 6 * u + 10 + theta (2 * u + 1) := by
  have hmod := turnInitD_mod_two (u + p) hp
  unfold dTilde
  rw [hmod]
  dsimp [turnInitD]
  rcases hp with rfl | rfl
  · simp only [Nat.add_zero, show ¬ (0 = 1) by decide, and_false, ↓reduceIte]
    unfold psi
    omega
  · simp only [show ¬ (u + 1 = 0) by omega, false_and, ↓reduceIte]
    have harg : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
    rw [harg]
    unfold psi
    omega

/-- **Theorem (`THM-EUCLIDEAN-CASCADE-CRITERION`)**:
In Euclidean coordinates `u = x - d % 2` (`x = u + d % 2`) and `v = casBeta d / 2`, the Cascade
vs Turnaround boundary is the pure inequality `v ≤ u` without parity-dependent offsets. -/
theorem isCascadeState_iff_euclidean (u d : ℕ) :
    IsCascadeState (.D (u + d % 2) d) = true ↔ casBeta d / 2 ≤ u := by
  rw [isCascadeState_iff_casOffset]
  unfold casOffset casBeta
  rcases Nat.mod_two_eq_zero_or_one d with hp | hp <;> simp [hp] <;> omega

/-! ## 2. Unified `turnGap` Dynamics & Universal Zero-Underflow vs Reset Parity Laws -/

/-- Even Turnaround deficit `casOffset d - 2 * x` (`> 0` iff `.D x d` is a Turnaround state). -/
def turnGap (x d : ℕ) : ℕ :=
  casOffset d - 2 * x

theorem turnGap_even (x d : ℕ) : turnGap x d % 2 = 0 := by
  unfold turnGap
  have hco := casOffset_even d
  omega

theorem isCascadeState_false_iff_turnGap_pos (x d : ℕ) :
    IsCascadeState (.D x d) = false ↔ 0 < turnGap x d := by
  unfold turnGap
  by_cases hc : IsCascadeState (.D x d) = true
  · have hle := (isCascadeState_iff_casOffset x d).mp hc
    simp [hc]; omega
  · simp only [Bool.not_eq_true] at hc
    have hlt : 2 * x < casOffset d := by
      by_contra hge
      have hct := (isCascadeState_iff_casOffset x d).mpr (by omega)
      rw [hc] at hct; cases hct
    simp [hc]; omega

theorem tauCasIter_mod_two : ∀ (r d : ℕ), tauCasIter r d % 2 = d % 2
  | 0, d => rfl
  | r + 1, d => by
    rw [tauCasIter_succ, tauCasIter_mod_two r (tauCas d), tauCas_parity]

/-- **Theorem (`THM-ERANEXT-TURNGAP-PARITY-ZERO`)**:
In the `r = 0` bucket (`d₀ < eraFiberBase x₀ (d₀ % 2) 0`), any non-underflowing Turnaround state
evaluates to `.D x₁ d₁` with `d₁ % 2 = 1 - d₀ % 2` (universal parity flip, *including* `.D 0 7`
and all `.D 0 (2 * k + 1)`) and `turnGap x₁ d₁ = eraFiberBase x₀ (d₀ % 2) 0 - d₀`. -/
theorem eraNext_zero_underflow_zero_turnGap {x₀ d₀ : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hlt0 : d₀ < eraFiberBase x₀ (d₀ % 2) 0)
    (hno0 : NoUnderflowAt (.D x₀ d₀)) :
    ∃ x₁ d₁ : ℕ,
      eraNext (.D x₀ d₀) = some (.D x₁ d₁) ∧
      d₁ = turnInitD x₀ (d₀ % 2) ∧
      d₁ % 2 = 1 - d₀ % 2 ∧
      turnGap x₁ d₁ = eraFiberBase x₀ (d₀ % 2) 0 - d₀ := by
  obtain ⟨x₁, hera, hgap⟩ := eraNext_closed_form_zero hturn hlt0 hno0
  rw [tauCasIter_zero] at hera hgap
  refine ⟨x₁, turnInitD x₀ (d₀ % 2), hera, rfl, ?_, ?_⟩
  · exact turnInitD_mod_two x₀ (Nat.mod_two_eq_zero_or_one d₀)
  · unfold turnGap
    omega

/-- **Theorem (`THM-ERANEXT-TURNGAP-PARITY-SUCC`)**:
In the `r = k + 1` bucket (`eraFiberBase x₀ p k ≤ d₀ < eraFiberBase x₀ p (k + 1)`), any
zero-underflow Turnaround state evaluates to `.D x₁ d₁` with `d₁ % 2 = 1 - d₀ % 2` and
`turnGap x₁ d₁ = eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀`. -/
theorem eraNext_zero_underflow_succ_turnGap {x₀ d₀ k : ℕ}
    (hturn : IsCascadeState (.D x₀ d₀) = false)
    (hle : eraFiberBase x₀ (d₀ % 2) k ≤ d₀)
    (hlt : d₀ < eraFiberBase x₀ (d₀ % 2) (k + 1))
    (hmin : minA (eraFiberBeta x₀ (d₀ % 2) k) ≤ d₀ - eraFiberBase x₀ (d₀ % 2) k) :
    ∃ x₁ d₁ : ℕ,
      eraNext (.D x₀ d₀) = some (.D x₁ d₁) ∧
      d₁ = tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2)) ∧
      d₁ % 2 = 1 - d₀ % 2 ∧
      turnGap x₁ d₁ = eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀ := by
  obtain ⟨x₁, hera, hgap⟩ := eraNext_closed_form_succ hturn hle hlt hmin
  refine ⟨x₁, tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2)), hera, rfl, ?_, ?_⟩
  · rw [tauCasIter_mod_two, turnInitD_mod_two x₀ (Nat.mod_two_eq_zero_or_one d₀)]
  · unfold turnGap
    omega

/-- Exact count of harmless `a = 0` underflow resets occurring on `3 * j + 2` branches inside
`drainBSingle a b d` (independent of `d`). -/
def drainBResets (a b : ℕ) : ℕ :=
  if hb : b = 0 then
    0
  else if (b - 1) % 3 = 0 then
    if a = 0 then 0 else drainBResets (a - 1) ((b - 1) / 3)
  else if hr1 : (b - 1) % 3 = 1 then
    if a = 0 then 1 + drainBResets 0 ((b - 1) / 3)
    else
      have : (b - 1) / 3 + 1 < b := by omega
      drainBResets (a - 1) ((b - 1) / 3 + 1)
  else
    drainBResets (a + 1) ((b - 1) / 3)
termination_by b
decreasing_by
  all_goals omega

theorem drainBResets_eq_zero_of_ge_minA (b : ℕ) : ∀ {a : ℕ},
    minA b ≤ a → drainBResets a b = 0 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hmin
    rw [drainBResets]
    by_cases hb0 : b = 0
    · simp [hb0]
    · rw [minA] at hmin
      simp only [hb0, ↓reduceDIte] at hmin ⊢
      by_cases hr0 : (b - 1) % 3 = 0
      · simp only [hr0, ↓reduceIte] at hmin ⊢
        have ha0 : ¬ a = 0 := by omega
        simp only [ha0, ↓reduceIte]
        exact ih ((b - 1) / 3) (by omega) (by omega)
      · simp only [hr0, ↓reduceIte] at hmin ⊢
        by_cases hr1 : (b - 1) % 3 = 1
        · simp only [hr1, ↓reduceIte, ↓reduceDIte] at hmin ⊢
          have ha0 : ¬ a = 0 := by omega
          simp only [ha0, ↓reduceIte]
          exact ih ((b - 1) / 3 + 1) (by omega) (by omega)
        · simp only [hr1, ↓reduceIte, ↓reduceDIte] at hmin ⊢
          exact ih ((b - 1) / 3) (by omega) (by omega)

/-- **Theorem (`THM-DRAINB-HARMLESS-RESET-PARITY-LAW`)**:
Across *all* `(a, b, d) ∈ ℕ³` (including arbitrary multiple harmless underflows), whenever
`drainB a b d = some (.D a' d')`, the output parity satisfies the exact identity
`d' % 2 = (d + b + drainBResets a b) % 2`: each harmless `a = 0` reset on `3 * j + 2` flips output
parity by exactly `+ 1 (mod 2)` relative to the zero-underflow sector. -/
theorem drainB_parity_reset_law (b : ℕ) : ∀ (a d a' d' : ℕ),
    drainB a b d = some (.D a' d') →
    d' % 2 = (d + b + drainBResets a b) % 2 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d a' d' hdr
    rw [← drainBSingle_eq_drainB] at hdr
    rw [drainBSingle] at hdr
    rw [drainBResets]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [↓reduceDIte, Option.some.injEq, HighLevelState.D.injEq] at hdr ⊢
      rcases hdr with ⟨_, rfl⟩
      omega
    · simp only [hb0, ↓reduceDIte] at hdr ⊢
      by_cases hr0 : (b - 1) % 3 = 0
      · simp only [hr0, ↓reduceIte] at hdr ⊢
        by_cases ha0 : a = 0
        · simp [ha0] at hdr
        · simp only [ha0, ↓reduceIte] at hdr ⊢
          rw [drainBSingle_eq_drainB] at hdr
          have hrec := ih ((b - 1) / 3) (by omega) (a - 1) (d + 6 * ((b - 1) / 3) + 7) a' d' hdr
          omega
      · simp only [hr0, ↓reduceIte] at hdr ⊢
        by_cases hr1 : (b - 1) % 3 = 1
        · simp only [hr1, ↓reduceDIte] at hdr ⊢
          by_cases ha0 : a = 0
          · simp only [ha0, ↓reduceIte] at hdr ⊢
            rw [drainBSingle_eq_drainB] at hdr
            have hrec := ih ((b - 1) / 3) (by omega) 0 (d + 6 * ((b - 1) / 3) + 7) a' d' hdr
            omega
          · simp only [ha0, ↓reduceIte] at hdr ⊢
            rw [drainBSingle_eq_drainB] at hdr
            have hrec := ih ((b - 1) / 3 + 1) (by omega) (a - 1) (d + 6 * ((b - 1) / 3) + 5) a' d' hdr
            omega
        · simp only [hr1, ↓reduceDIte] at hdr ⊢
          rw [drainBSingle_eq_drainB] at hdr
          have hrec := ih ((b - 1) / 3) (by omega) (a + 1) (d + 6 * ((b - 1) / 3) + 9) a' d' hdr
          omega

/-! ## 3. Two-Sided Diophantine Threshold Separation Criterion -/

/-- Exact minimum Turnaround reserve `minA` required at Turnaround state `.D x d`. -/
def turnReserveMinA (x d : ℕ) : ℕ :=
  if x = 0 ∧ d % 2 = 1 then 0
  else if d % 2 = 1 then minA (2 * x - 1)
  else minA (2 * x + 1)

theorem noUnderflowAt_turnaround_iff_turnGap {x d : ℕ}
    (hturn : IsCascadeState (.D x d) = false) :
    NoUnderflowAt (.D x d) ↔ turnReserveMinA x d + 1 ≤ turnGap x d := by
  have hpos := (isCascadeState_false_iff_turnGap_pos x d).mp hturn
  unfold turnGap casOffset at hpos
  unfold NoUnderflowAt turnReserveMinA turnGap casOffset
  dsimp only
  by_cases hshort : x = 0 ∧ d % 2 = 1
  · rcases hshort with ⟨rfl, hd1⟩
    simp [hd1]
  · by_cases hd1 : d % 2 = 1
    · have hx_ne : x ≠ 0 := by omega
      have hlt_cas : ¬ (2 * x ≥ d + 5) := by simp [hd1] at hpos; omega
      simp only [hd1, hx_ne, false_and, true_and, hlt_cas, ↓reduceIte]
      omega
    · split_ifs at hpos ⊢ <;> omega

/-- **Theorem (`THM-TWO-SIDED-FIBER-SEPARATION`)**:
Suppose `S : EvenState → Prop` is a family of Turnaround states containing `.D 0 7` such that
every `.D x₀ d₀` in `S` with `NoUnderflowAt (.D x₀ d₀)` stays outside the two-sided `minA`
neighborhood of `eraFiberBase x₀ (d₀ % 2) k`:
1. (`r = 0` ceiling margin): if `d₀ < B₀`, the closed-form successor `.D x₁ d₁` lies in `S` and
   satisfies `turnReserveMinA x₁ d₁ + 1 ≤ B₀ - d₀`;
2. (`r = k + 1` floor & ceiling margins): if `B_k ≤ d₀ < B_{k+1}`, then
   `minA (eraFiberBeta x₀ (d₀ % 2) k) ≤ d₀ - B_k` (floor margin) and the closed-form successor
   `.D x₁ d₁` lies in `S` and satisfies `turnReserveMinA x₁ d₁ + 1 ≤ B_{k+1} - d₀` (ceiling margin).

Then Holdout #623 never halts (`IsDoesNotHalt target`). -/
theorem isDoesNotHalt_of_two_sided_fiber_separation
    (S : EvenState → Prop)
    (hstart : S (.D 0 7))
    (hturn_S : ∀ s, S s → IsCascadeState s = false)
    (hsep0 : ∀ x₀ d₀, S (.D x₀ d₀) → NoUnderflowAt (.D x₀ d₀) →
      d₀ < eraFiberBase x₀ (d₀ % 2) 0 →
      ∀ x₁, eraNext (.D x₀ d₀) = some (.D x₁ (turnInitD x₀ (d₀ % 2))) →
      turnGap x₁ (turnInitD x₀ (d₀ % 2)) = eraFiberBase x₀ (d₀ % 2) 0 - d₀ →
      S (.D x₁ (turnInitD x₀ (d₀ % 2))) ∧
        turnReserveMinA x₁ (turnInitD x₀ (d₀ % 2)) + 1 ≤ eraFiberBase x₀ (d₀ % 2) 0 - d₀)
    (hsepsucc : ∀ x₀ d₀ k, S (.D x₀ d₀) → NoUnderflowAt (.D x₀ d₀) →
      eraFiberBase x₀ (d₀ % 2) k ≤ d₀ → d₀ < eraFiberBase x₀ (d₀ % 2) (k + 1) →
      minA (eraFiberBeta x₀ (d₀ % 2) k) ≤ d₀ - eraFiberBase x₀ (d₀ % 2) k ∧
      ∀ x₁, eraNext (.D x₀ d₀) = some (.D x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2)))) →
      turnGap x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2))) =
        eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀ →
      S (.D x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2)))) ∧
        turnReserveMinA x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2))) + 1 ≤
          eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀) :
    IsDoesNotHalt target := by
  rw [isDoesNotHalt_iff_era_acceleration]
  intro ⟨n, hn⟩
  suffices hinv : ∀ m s, (Option.bind · eraNext)^[m] (some evenStart) = some s →
      S s ∧ NoUnderflowAt s by
    induction n with
    | zero => simp at hn
    | succ m ih =>
      rw [Function.iterate_succ', Function.comp_apply] at hn
      rcases hm : (Option.bind · eraNext)^[m] (some evenStart) with _ | sm
      · exact ih (by simp [hm])
      · rw [hm] at hn
        dsimp only [Option.bind_some] at hn
        obtain ⟨hSm, hnom⟩ := hinv m sm hm
        rcases sm with ⟨x₀, d₀⟩
        have hturn := hturn_S (.D x₀ d₀) hSm
        rcases eraFiberBase_partition x₀ d₀ with hlt0 | ⟨k, ⟨hle, hlt⟩, _⟩
        · obtain ⟨x₁, _, hera, _, _, _⟩ := eraNext_zero_underflow_zero_turnGap hturn hlt0 hnom
          rw [hera] at hn; simp at hn
        · have hmin := (hsepsucc x₀ d₀ k hSm hnom hle hlt).1
          obtain ⟨x₁, _, hera, _, _, _⟩ := eraNext_zero_underflow_succ_turnGap hturn hle hlt hmin
          rw [hera] at hn; simp at hn
  intro m
  induction m with
  | zero =>
    intro s hs
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hs
    subst hs
    refine ⟨hstart, ?_⟩
    unfold evenStart NoUnderflowAt
    decide
  | succ m ih =>
    intro s' hs'
    rw [Function.iterate_succ', Function.comp_apply] at hs'
    rcases hm : (Option.bind · eraNext)^[m] (some evenStart) with _ | sm
    · rw [hm] at hs'; cases hs'
    · rw [hm] at hs'
      dsimp only [Option.bind_some] at hs'
      obtain ⟨hSm, hnom⟩ := ih sm hm
      rcases sm with ⟨x₀, d₀⟩
      have hturn := hturn_S (.D x₀ d₀) hSm
      rcases eraFiberBase_partition x₀ d₀ with hlt0 | ⟨k, ⟨hle, hlt⟩, _⟩
      · obtain ⟨x₁, d₁, hera, hd₁, _, hgap⟩ := eraNext_zero_underflow_zero_turnGap hturn hlt0 hnom
        subst hd₁
        rw [hera] at hs'
        cases hs'
        obtain ⟨hS₁, hres₁⟩ := hsep0 x₀ d₀ hSm hnom hlt0 x₁ hera hgap
        have hturn₁ := hturn_S _ hS₁
        refine ⟨hS₁, (noUnderflowAt_turnaround_iff_turnGap hturn₁).mpr ?_⟩
        rw [hgap]; exact hres₁
      · obtain ⟨hmin, hstep_succ⟩ := hsepsucc x₀ d₀ k hSm hnom hle hlt
        obtain ⟨x₁, d₁, hera, hd₁, _, hgap⟩ :=
          eraNext_zero_underflow_succ_turnGap hturn hle hlt hmin
        subst hd₁
        rw [hera] at hs'
        cases hs'
        obtain ⟨hS₁, hres₁⟩ := hstep_succ x₁ hera hgap
        have hturn₁ := hturn_S _ hS₁
        refine ⟨hS₁, (noUnderflowAt_turnaround_iff_turnGap hturn₁).mpr ?_⟩
        rw [hgap]; exact hres₁

theorem isDoesNotHalt_568_of_two_sided_fiber_separation
    (S : EvenState → Prop)
    (hstart : S (.D 0 7))
    (hturn_S : ∀ s, S s → IsCascadeState s = false)
    (hsep0 : ∀ x₀ d₀, S (.D x₀ d₀) → NoUnderflowAt (.D x₀ d₀) →
      d₀ < eraFiberBase x₀ (d₀ % 2) 0 →
      ∀ x₁, eraNext (.D x₀ d₀) = some (.D x₁ (turnInitD x₀ (d₀ % 2))) →
      turnGap x₁ (turnInitD x₀ (d₀ % 2)) = eraFiberBase x₀ (d₀ % 2) 0 - d₀ →
      S (.D x₁ (turnInitD x₀ (d₀ % 2))) ∧
        turnReserveMinA x₁ (turnInitD x₀ (d₀ % 2)) + 1 ≤ eraFiberBase x₀ (d₀ % 2) 0 - d₀)
    (hsepsucc : ∀ x₀ d₀ k, S (.D x₀ d₀) → NoUnderflowAt (.D x₀ d₀) →
      eraFiberBase x₀ (d₀ % 2) k ≤ d₀ → d₀ < eraFiberBase x₀ (d₀ % 2) (k + 1) →
      minA (eraFiberBeta x₀ (d₀ % 2) k) ≤ d₀ - eraFiberBase x₀ (d₀ % 2) k ∧
      ∀ x₁, eraNext (.D x₀ d₀) = some (.D x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2)))) →
      turnGap x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2))) =
        eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀ →
      S (.D x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2)))) ∧
        turnReserveMinA x₁ (tauCasIter (k + 1) (turnInitD x₀ (d₀ % 2))) + 1 ≤
          eraFiberBase x₀ (d₀ % 2) (k + 1) - d₀) :
    IsDoesNotHalt target568 :=
  isDoesNotHalt_568_iff_623.mpr
    (isDoesNotHalt_of_two_sided_fiber_separation S hstart hturn_S hsep0 hsepsucc)

/-! ## 4. Base-3 Piecewise-Möbius Era Skeleton & Exact Perron–Frobenius Eigenfunction -/

private theorem rat_div_mul_cancel' {a b : ℚ} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

private theorem rat_pow3_ge_one' (n : ℕ) : (1 : ℚ) ≤ (3 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ']; linarith

private theorem nat_pow3_odd : ∀ n : ℕ, 3 ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ]
    have ih := nat_pow3_odd n
    omega

/-- Branch denominator `A_r = (3 ^ (r + 1) - 1) / 2` (`1, 4, 13, 40, 121, ...`) of the asymptotic
projective Poincaré Era-Return Map on `ρ = 2 * x / casOffset d ∈ (0, 1]`. -/
def base3GaussDenom (r : ℕ) : ℕ :=
  (3 ^ (r + 1) - 1) / 2

theorem two_mul_base3GaussDenom_add_one (r : ℕ) :
    2 * base3GaussDenom r + 1 = 3 ^ (r + 1) := by
  unfold base3GaussDenom
  have hodd := nat_pow3_odd (r + 1)
  generalize 3 ^ (r + 1) = P at hodd ⊢
  omega

/-- Exact telescoping width law `A_{r+1} = A_r + 3 ^ (r + 1)` governing the projective cylinder
partition `[1 / A_{r+1}, 1 / A_r)` of `(0, 1]`. -/
theorem base3GaussDenom_succ (r : ℕ) :
    base3GaussDenom (r + 1) = base3GaussDenom r + 3 ^ (r + 1) := by
  have h1 := two_mul_base3GaussDenom_add_one r
  have h2 := two_mul_base3GaussDenom_add_one (r + 1)
  have hp : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [Nat.pow_succ]; ring
  omega

/-- Unnormalized Poincaré–Gauss invariant density `1 / ((1 + ρ) * (1 + 2 * ρ))` on `ρ ∈ [0, 1]`
(the Jacobian pushforward of `1 / (1 + w)` from the Turnaround sector `w ∈ (1/3, 1)` under
`w = 1 / (1 + 2 * ρ)`). -/
def base3GaussDensity (ρ : ℚ) : ℚ :=
  1 / ((1 + ρ) * (1 + 2 * ρ))

/-- Inverse of the `r`-th projective Era-Return branch `G_3(ρ₀) = (ρ₀⁻¹ - A_r) / 3 ^ (r + 1)`. -/
def base3GaussInvBranch (r : ℕ) (ρ : ℚ) : ℚ :=
  2 / ((3 : ℚ) ^ (r + 1) * (1 + 2 * ρ) - 1)

/-- Absolute Jacobian `|g_r'(ρ)|` of `base3GaussInvBranch r`. -/
def base3GaussJacobian (r : ℕ) (ρ : ℚ) : ℚ :=
  4 * (3 : ℚ) ^ (r + 1) / ((3 : ℚ) ^ (r + 1) * (1 + 2 * ρ) - 1) ^ 2

/-- Partial sum `∑_{r=0}^N |g_r'(ρ)| * f(g_r(ρ))` of the Perron–Frobenius transfer operator. -/
def base3GaussPFPartial : ℕ → ℚ → ℚ
  | 0, ρ => base3GaussJacobian 0 ρ * base3GaussDensity (base3GaussInvBranch 0 ρ)
  | N + 1, ρ =>
      base3GaussPFPartial N ρ +
        base3GaussJacobian (N + 1) ρ * base3GaussDensity (base3GaussInvBranch (N + 1) ρ)

/-- **Lemma (`LEM-BASE3-GAUSS-PF-TERM`)**:
Each individual transfer-operator branch `|g_r'(ρ)| * f(g_r(ρ))` telescopes exactly as
`2 / ((1 + 2 * ρ) * (3 ^ r * (1 + 2 * ρ) + 1)) - 2 / ((1 + 2 * ρ) * (3 ^ (r + 1) * (1 + 2 * ρ) + 1))`. -/
theorem base3Gauss_perron_frobenius_term (r : ℕ) {ρ : ℚ} (hρ : 0 ≤ ρ) :
    base3GaussJacobian r ρ * base3GaussDensity (base3GaussInvBranch r ρ) =
      2 / ((1 + 2 * ρ) * ((3 : ℚ) ^ r * (1 + 2 * ρ) + 1)) -
        2 / ((1 + 2 * ρ) * ((3 : ℚ) ^ (r + 1) * (1 + 2 * ρ) + 1)) := by
  unfold base3GaussJacobian base3GaussDensity
  set w : ℚ := 1 + 2 * ρ
  set P0 : ℚ := (3 : ℚ) ^ r * w
  set g : ℚ := base3GaussInvBranch r ρ
  have hw : 1 ≤ w := by dsimp [w]; linarith
  have hpow : (1 : ℚ) ≤ (3 : ℚ) ^ r := rat_pow3_ge_one' r
  have hP0 : 1 ≤ P0 := by
    dsimp [P0]
    calc (1 : ℚ) = 1 * 1 := by ring
      _ ≤ (3 : ℚ) ^ r * w := mul_le_mul hpow hw (by linarith) (by linarith)
  have hP1_eq : (3 : ℚ) ^ (r + 1) * w = 3 * P0 := by
    dsimp [P0]; rw [pow_succ']; ring
  have hd_sub : 3 * P0 - 1 ≠ 0 := by linarith
  have hd_sq : (3 * P0 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd_sub
  have hd0 : P0 + 1 ≠ 0 := by linarith
  have hd1 : 3 * P0 + 1 ≠ 0 := by linarith
  have hw_ne : w ≠ 0 := by linarith
  have hg_mul : g * (3 * P0 - 1) = 2 := by
    dsimp [g, base3GaussInvBranch]
    change (2 / ((3 : ℚ) ^ (r + 1) * w - 1)) * (3 * P0 - 1) = 2
    rw [hP1_eq]
    exact rat_div_mul_cancel' hd_sub
  have hg1 : (1 + g) * (3 * P0 - 1) = 3 * P0 + 1 := by
    calc (1 + g) * (3 * P0 - 1) = (3 * P0 - 1) + g * (3 * P0 - 1) := by ring
      _ = (3 * P0 - 1) + 2 := by rw [hg_mul]
      _ = 3 * P0 + 1 := by ring
  have hg2 : (1 + 2 * g) * (3 * P0 - 1) = 3 * (P0 + 1) := by
    calc (1 + 2 * g) * (3 * P0 - 1) = (3 * P0 - 1) + 2 * (g * (3 * P0 - 1)) := by ring
      _ = (3 * P0 - 1) + 4 := by rw [hg_mul]; ring
      _ = 3 * (P0 + 1) := by ring
  have hg_prod : ((1 + g) * (1 + 2 * g)) * (3 * P0 - 1) ^ 2 = 3 * (P0 + 1) * (3 * P0 + 1) := by
    calc ((1 + g) * (1 + 2 * g)) * (3 * P0 - 1) ^ 2
        = ((1 + g) * (3 * P0 - 1)) * ((1 + 2 * g) * (3 * P0 - 1)) := by ring
      _ = 3 * (P0 + 1) * (3 * P0 + 1) := by rw [hg1, hg2]; ring
  have hg_ne : (1 + g) * (1 + 2 * g) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hg_prod
    have hpos : 0 < 3 * (P0 + 1) * (3 * P0 + 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hmid : (4 * (3 : ℚ) ^ (r + 1) / (3 * P0 - 1) ^ 2) * (1 / ((1 + g) * (1 + 2 * g))) =
      (4 * (3 : ℚ) ^ r) / ((P0 + 1) * (3 * P0 + 1)) := by
    have hbig_ne : ((1 + g) * (1 + 2 * g)) * (3 * P0 - 1) ^ 2 ≠ 0 := mul_ne_zero hg_ne hd_sq
    apply mul_right_cancel₀ hbig_ne
    have c1 := rat_div_mul_cancel' (a := 4 * (3 : ℚ) ^ (r + 1)) hd_sq
    have c2 := rat_div_mul_cancel' (a := (1 : ℚ)) hg_ne
    have c3 := rat_div_mul_cancel' (a := 4 * (3 : ℚ) ^ r) (mul_ne_zero hd0 hd1)
    have hpow_succ : (3 : ℚ) ^ (r + 1) = 3 * (3 : ℚ) ^ r := pow_succ' 3 r
    calc (4 * (3 : ℚ) ^ (r + 1) / (3 * P0 - 1) ^ 2) * (1 / ((1 + g) * (1 + 2 * g))) *
            (((1 + g) * (1 + 2 * g)) * (3 * P0 - 1) ^ 2)
        = ((4 * (3 : ℚ) ^ (r + 1) / (3 * P0 - 1) ^ 2) * (3 * P0 - 1) ^ 2) *
            ((1 / ((1 + g) * (1 + 2 * g))) * ((1 + g) * (1 + 2 * g))) := by ring
      _ = 4 * (3 : ℚ) ^ (r + 1) * 1 := by rw [c1, c2]
      _ = 3 * (4 * (3 : ℚ) ^ r) := by rw [hpow_succ]; ring
      _ = 3 * (((4 * (3 : ℚ) ^ r) / ((P0 + 1) * (3 * P0 + 1))) * ((P0 + 1) * (3 * P0 + 1))) := by
            rw [c3]
      _ = ((4 * (3 : ℚ) ^ r) / ((P0 + 1) * (3 * P0 + 1))) *
            (3 * (P0 + 1) * (3 * P0 + 1)) := by ring
      _ = ((4 * (3 : ℚ) ^ r) / ((P0 + 1) * (3 * P0 + 1))) *
            (((1 + g) * (1 + 2 * g)) * (3 * P0 - 1) ^ 2) := by rw [hg_prod]
  change (4 * (3 : ℚ) ^ (r + 1) / ((3 : ℚ) ^ (r + 1) * w - 1) ^ 2) *
      (1 / ((1 + g) * (1 + 2 * g))) =
    2 / (w * (P0 + 1)) - 2 / (w * ((3 : ℚ) ^ (r + 1) * w + 1))
  rw [hP1_eq, hmid]
  have hden_rhs : w * ((P0 + 1) * (3 * P0 + 1)) ≠ 0 := mul_ne_zero hw_ne (mul_ne_zero hd0 hd1)
  apply mul_right_cancel₀ hden_rhs
  have c4 := rat_div_mul_cancel' (a := 4 * (3 : ℚ) ^ r) (mul_ne_zero hd0 hd1)
  have c5 := rat_div_mul_cancel' (a := (2 : ℚ)) (mul_ne_zero hw_ne hd0)
  have c6 := rat_div_mul_cancel' (a := (2 : ℚ)) (mul_ne_zero hw_ne hd1)
  calc ((4 * (3 : ℚ) ^ r) / ((P0 + 1) * (3 * P0 + 1))) * (w * ((P0 + 1) * (3 * P0 + 1)))
      = (((4 * (3 : ℚ) ^ r) / ((P0 + 1) * (3 * P0 + 1))) * ((P0 + 1) * (3 * P0 + 1))) * w := by
          ring
    _ = 4 * P0 := by rw [c4]; dsimp [P0]; ring
    _ = 2 * (3 * P0 + 1) - 2 * (P0 + 1) := by ring
    _ = ((2 / (w * (P0 + 1))) * (w * (P0 + 1))) * (3 * P0 + 1) -
          ((2 / (w * (3 * P0 + 1))) * (w * (3 * P0 + 1))) * (P0 + 1) := by rw [c5, c6]
    _ = (2 / (w * (P0 + 1)) - 2 / (w * (3 * P0 + 1))) * (w * ((P0 + 1) * (3 * P0 + 1))) := by
          ring

/-- **Theorem (`THM-BASE3-GAUSS-PF-TELESCOPING-SUM`)**:
For every `N : ℕ` and every rational `ρ ≥ 0`, the partial Perron–Frobenius sum of the base-3
piecewise-Möbius Poincaré Era-Return Map evaluates in exact closed rational form to
`base3GaussDensity ρ - 2 / ((1 + 2 * ρ) * (3 ^ (N + 1) * (1 + 2 * ρ) + 1))`,
whose `N → ∞` remainder vanishes exponentially at rate `O(3 ^ (-N))`. -/
theorem base3Gauss_perron_frobenius_sum : ∀ (N : ℕ) {ρ : ℚ}, 0 ≤ ρ →
    base3GaussPFPartial N ρ =
      base3GaussDensity ρ -
        2 / ((1 + 2 * ρ) * ((3 : ℚ) ^ (N + 1) * (1 + 2 * ρ) + 1))
  | 0, ρ, hρ => by
    unfold base3GaussPFPartial
    rw [base3Gauss_perron_frobenius_term 0 hρ]
    have h0 : 2 / ((1 + 2 * ρ) * ((3 : ℚ) ^ 0 * (1 + 2 * ρ) + 1)) = base3GaussDensity ρ := by
      unfold base3GaussDensity
      simp only [pow_zero, one_mul]
      have hd1 : (1 + ρ) * (1 + 2 * ρ) ≠ 0 :=
        mul_ne_zero (by linarith) (by linarith)
      have hd2 : (1 + 2 * ρ) * (1 + 2 * ρ + 1) ≠ 0 :=
        mul_ne_zero (by linarith) (by linarith)
      apply mul_right_cancel₀ hd2
      have c1 := rat_div_mul_cancel' (a := (2 : ℚ)) hd2
      have c2 := rat_div_mul_cancel' (a := (1 : ℚ)) hd1
      calc (2 / ((1 + 2 * ρ) * (1 + 2 * ρ + 1))) * ((1 + 2 * ρ) * (1 + 2 * ρ + 1))
          = 2 := c1
        _ = 2 * ((1 / ((1 + ρ) * (1 + 2 * ρ))) * ((1 + ρ) * (1 + 2 * ρ))) := by rw [c2]; ring
        _ = (1 / ((1 + ρ) * (1 + 2 * ρ))) * ((1 + 2 * ρ) * (1 + 2 * ρ + 1)) := by ring
    rw [h0]
  | N + 1, ρ, hρ => by
    unfold base3GaussPFPartial
    rw [base3Gauss_perron_frobenius_sum N hρ, base3Gauss_perron_frobenius_term (N + 1) hρ]
    ring

end Holdout623
