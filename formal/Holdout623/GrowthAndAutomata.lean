import Holdout623.Valuation
import Holdout623.Sibling568

/-!
# Universal 2-Era Exponential Growth, `v₃(b + 1)` Underflow Trichotomy & Two-DFA CTL Impossibility

This module establishes four unconditional structural theorems for BB(6) Holdout #623
(`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`) and Sibling #568:

1. **Exact `v₃(b + 1)` Fatal-vs-Harmless Underflow Trichotomy at `a = 0`
   (`drainB_zero_pow3_mul_reduce`, `drainB_zero_pow3_trichotomy`)**:
   Writing `b + 1 = 3 ^ m * u` with `u ≥ 1` and `u % 3 ≠ 0`, `drainB 0 b d` executes `m`
   consecutive harmless underflows to `drainB 0 (u - 1) d'`, splitting into three exact regimes:
   - `u = 1` (`b = 3 ^ m - 1`): harmless termination at `some (.D 0 d')`;
   - `u % 3 = 2`: fatal underflow (`none`);
   - `u % 3 = 1` with `u ≥ 4`: bounce-back recovery from `a = 0` to `a = 1`.
2. **Pure Zero-Underflow Structure of Halting Eras (`eraNext_eq_some_of_harmless_underflow`,
   `eraNext_eq_none_imp_noUnderflowAt`)**:
   Any harmless underflow immediately forces `IsCascadeState = false` with `evenNext ≠ none`,
   terminating `cascadeRun` safely. Consequently, *every* transition inside a halting era prior to
   the final `none` executes with zero internal underflows (`NoUnderflowAt`).
3. **Sharp Universal 2-Era Exponential Growth (`drainB_two_a_add_d_ge`,
   `eraNext_two_step_exponential_growth`, `era_even_steps_exp_growth`)**:
   Across *all* `(a, b, d) ∈ ℕ³` (including arbitrary harmless underflows), `2 * a + 3 * b + d ≤
   2 * a' + d'` and `d' ≤ d + 7 * b`. Combining the Turnaround potential bounds with `cascadeRun`
   monotonicity yields `3 * evenMass s₀ + 15 ≤ 2 * evenMass s₂` across *every* 2-era transition
   from the Turnaround cone, bounding backward era depth logarithmically by `O(log_{3/2} M)`.
   We also prove `.D 0 0` is a global Garden-of-Eden state and the unique predecessor of
   `evenStart = .D 0 7`.
4. **Universal 2D Halting Congruence Density & Unconditional Two-DFA CTL Impossibility
   (`halt1_dense_mod2D`, `ctlCheck_target_eq_false`, `ctlCheck_target568_eq_false`)**:
   1-step halting states `evenNext (.D x d) = none` occur arbitrarily far out in *every* 2D residue
   class `(r_x, r_d) mod M` for *every* `M ≥ 1`. Combined with finite-DFA pumping on `Fin nR`,
   this proves unconditionally that `BusyBeaver.CtlCert.ctlCheck` returns `false` for **every**
   finite state count `(nL, nR) ∈ ℕ²` on both Holdout #623 and Sibling #568.
-/

namespace Holdout623

open Turing BusyBeaver SixState
open BusyBeaver.Excursion
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

private theorem pow3_pos_ga (n : ℕ) : 1 ≤ 3 ^ n :=
  Nat.pos_of_ne_zero (pow_ne_zero n (by decide))

private theorem pow3_odd_ga : ∀ n : ℕ, 3 ^ n % 2 = 1
  | 0 => by decide
  | k + 1 => by have h := pow3_odd_ga k; rw [Nat.pow_succ]; omega

/-! ## 1. Exact `v₃(b + 1)` Underflow Trichotomy at `a = 0` -/

/-- Exact `m`-step harmless-underflow stripping at `a = 0`: for any `m, u, d : ℕ` with `1 ≤ u`,
`drainB 0 (3 ^ m * u - 1) d` strips all `m` factors of `3` from `b + 1 = 3 ^ m * u` and lands at
`drainB 0 (u - 1) d'` for some `d' ≥ d`. -/
theorem drainB_zero_pow3_mul_reduce (m : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    ∀ d : ℕ, ∃ d' : ℕ, d ≤ d' ∧ drainB 0 (3 ^ m * u - 1) d = drainB 0 (u - 1) d' := by
  induction m with
  | zero =>
    intro d
    exact ⟨d, le_rfl, by simp⟩
  | succ m ih =>
    intro d
    have hp := pow3_pos_ga m
    have hpos : 1 ≤ 3 ^ m * u := Nat.mul_pos hp hu
    have heq : 3 ^ (m + 1) * u - 1 = 3 * (3 ^ m * u - 1) + 2 := by
      have : 3 ^ (m + 1) * u = 3 * (3 ^ m * u) := by rw [pow_succ']; ring
      omega
    rw [heq, drainB_three_mul_add_two]
    simp only [↓reduceIte]
    obtain ⟨d', hd', hdr⟩ := ih (d + 6 * (3 ^ m * u - 1) + 7)
    exact ⟨d', by omega, hdr⟩

/-- **Theorem (`THM-V3-UNDERFLOW-TRICHOTOMY`)**:
Exact arithmetic classification of `drainB 0 b d` in terms of `b + 1 = 3 ^ m * u` (`1 ≤ u`,
`u % 3 ≠ 0`):
1. `u = 1` (`b = 3 ^ m - 1`): harmless termination at `some (.D 0 d')`;
2. `u % 3 = 2`: fatal underflow (`drainB 0 b d = none`);
3. `u % 3 = 1 ∧ 4 ≤ u`: bounce-back recovery to `a = 1` (`drainB 1 ((u - 4) / 3) d''`). -/
theorem drainB_zero_pow3_trichotomy (m u d : ℕ) (hu1 : 1 ≤ u) (hu3 : u % 3 ≠ 0) :
    (u = 1 → ∃ d', d ≤ d' ∧ drainB 0 (3 ^ m * u - 1) d = some (.D 0 d')) ∧
    (u % 3 = 2 → drainB 0 (3 ^ m * u - 1) d = none) ∧
    (u % 3 = 1 → 4 ≤ u → ∃ d'', d < d'' ∧
      drainB 0 (3 ^ m * u - 1) d = drainB 1 ((u - 4) / 3) d'') := by
  obtain ⟨d', hd', hred⟩ := drainB_zero_pow3_mul_reduce m hu1 d
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨d', hd', ?_⟩
    rw [hred, Nat.sub_self, drainB]
    simp
  · intro hmod2
    rw [hred]
    have hu_eq : u - 1 = 3 * ((u - 1) / 3) + 1 := by omega
    rw [hu_eq, drainB_three_mul_add_one]
    simp
  · intro hmod1 hu4
    set q := (u - 4) / 3
    have hu_eq : u - 1 = 3 * q + 3 := by omega
    refine ⟨d' + 6 * q + 9, by omega, ?_⟩
    rw [hred, hu_eq, drainB_three_mul_add_three, Nat.zero_add]

/-! ## 2. Zero Harmless Underflows Inside Any Halting Era & Garden-of-Eden Predecessor of `evenStart` -/

/-- Projection `d` on `EvenState`. -/
def evenD : EvenState → ℕ
  | .D _ d => d

theorem isCascadeState_false_of_six_mul_le {x d : ℕ} (h : 6 * x + 6 ≤ d) :
    IsCascadeState (.D x d) = false := by
  dsimp [IsCascadeState]
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · simp [hd0]; omega
  · simp [hd1]; omega

/-- **Theorem (`THM-ERA-SURVIVES-HARMLESS-UNDERFLOW`)**:
If `evenNext s₀ = some s₁` experiences a harmless underflow (`¬ NoUnderflowAt s₀`), then `s₁` lands
directly in the Turnaround cone (`IsCascadeState s₁ = false`), so `eraNext s₀ = some s₁ ≠ none`. -/
theorem eraNext_eq_some_of_harmless_underflow {s₀ s₁ : EvenState}
    (hstep : evenNext s₀ = some s₁) (hunder : ¬ NoUnderflowAt s₀) :
    eraNext s₀ = some s₁ := by
  rcases s₀ with ⟨x₀, d₀⟩
  rcases s₁ with ⟨x₁, d₁⟩
  have h6 : 6 * x₁ + 6 ≤ d₁ := by
    dsimp [NoUnderflowAt] at hunder
    dsimp [evenNext] at hstep
    split_ifs at hunder hstep with h1 h2 h3 h4
    · exact absurd trivial hunder
    · exact (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
    · exact (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
    · exact (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
    · exact (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
  have hncas := isCascadeState_false_of_six_mul_le h6
  unfold eraNext
  rw [hstep]
  dsimp only
  rw [cascadeRun]
  simp [hncas]

theorem cascadeRun_eq_none_imp_pure_zero_underflow (u : EvenState)
    (hcr : cascadeRun u = none) :
    evenNext u = none ∨ ∃ u', IsCascadeState u = true ∧ NoUnderflowAt u ∧
      evenNext u = some u' ∧ cascadeRun u' = none := by
  rw [cascadeRun] at hcr
  by_cases hc : IsCascadeState u = true
  · simp only [hc, ↓reduceDIte] at hcr
    rcases hn : evenNext u with _ | u'
    · exact Or.inl rfl
    · rw [hn] at hcr
      dsimp only at hcr
      refine Or.inr ⟨u', hc, ?_, rfl, hcr⟩
      by_contra hunder
      rcases u with ⟨xu, du⟩
      rcases u' with ⟨xu', du'⟩
      have h6 : 6 * xu' + 6 ≤ du' := by
        dsimp [NoUnderflowAt] at hunder
        dsimp [evenNext] at hn
        split_ifs at hunder hn with h1 h2 h3 h4
        · exact absurd trivial hunder
        · exact (drainBEven_post_underflow_safe (by omega) (by omega) hn).1
        · exact (drainBEven_post_underflow_safe (by omega) (by omega) hn).1
        · exact (drainBEven_post_underflow_safe (by omega) (by omega) hn).1
        · exact (drainBEven_post_underflow_safe (by omega) (by omega) hn).1
      have hncas := isCascadeState_false_of_six_mul_le h6
      rw [cascadeRun] at hcr
      simp [hncas] at hcr
  · simp [hc] at hcr

/-- **Theorem (`THM-HALTING-ERA-NO-UNDERFLOW`)**:
Whenever `eraNext s₀ = none`, either `evenNext s₀ = none` on the turnaround step itself, or `s₀`
steps with zero underflows (`NoUnderflowAt s₀`) to `u₁` with `cascadeRun u₁ = none`. -/
theorem eraNext_eq_none_imp_noUnderflowAt {s₀ : EvenState} (hera : eraNext s₀ = none) :
    evenNext s₀ = none ∨ ∃ u₁, NoUnderflowAt s₀ ∧ evenNext s₀ = some u₁ ∧ cascadeRun u₁ = none := by
  unfold eraNext at hera
  rcases hn : evenNext s₀ with _ | u₁
  · exact Or.inl rfl
  · rw [hn] at hera
    dsimp only at hera
    refine Or.inr ⟨u₁, ?_, rfl, hera⟩
    by_contra hunder
    have hsome := eraNext_eq_some_of_harmless_underflow hn hunder
    unfold eraNext at hsome
    rw [hn] at hsome
    dsimp only at hsome
    rw [hera] at hsome
    cases hsome

/-- Strict mass growth `evenMass s + 5 ≤ evenMass s'` along every `evenNext` step. -/
theorem evenNext_mass_strict_increase {s s' : EvenState} (h : evenNext s = some s') :
    evenMass s + 5 ≤ evenMass s' := by
  rcases s with ⟨x, d⟩
  rcases s' with ⟨x', d'⟩
  have hcomm := evenNext_commutes (.D x d)
  rw [h] at hcomm
  dsimp [evenToHigh, Option.map] at hcomm
  have hm := highLevelNext_mass_strict_mono hcomm.symm
  dsimp [evenMass]
  omega

/-- `.D 0 0` is a global Garden-of-Eden state across all of `EvenState`. -/
theorem garden_of_eden_zero_zero (s : EvenState) : evenNext s ≠ some (.D 0 0) := by
  intro h
  have hm := evenNext_mass_strict_increase h
  dsimp [evenMass] at hm
  omega

/-- `.D 0 0` is the unique predecessor of `evenStart = .D 0 7` across all of `EvenState`. -/
theorem evenStart_unique_predecessor {s : EvenState} :
    evenNext s = some evenStart ↔ s = .D 0 0 := by
  constructor
  · intro h
    rcases s with ⟨x, d⟩
    dsimp [evenStart] at h
    have hm := evenNext_mass_strict_increase h
    dsimp [evenMass] at hm
    have hx0 : x = 0 := by omega
    subst hx0
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · rfl
    · dsimp [evenNext] at h; simp at h
    · dsimp [evenNext, drainBEven] at h
      rw [drainB_succ_one_zero 2] at h
      simp at h
  · rintro rfl
    dsimp [evenNext, drainBEven, evenStart]
    rw [drainB_succ_one_zero 0]
    rfl

/-! ## 3. Universal `Q`-Monotonicity & Sharp 2-Era Exponential Mass Growth -/

/-- **Lemma (`LEM-UNIVERSAL-Q-MONOTONICITY`)**:
Across *all* `(a, b, d) ∈ ℕ³` (including arbitrary harmless underflows), `Q(a, b, d) = 2*a + 3*b + d`
never decreases under `drainB`: `drainB a b d = some (.D a' d') → 2 * a + 3 * b + d ≤ 2 * a' + d'`. -/
theorem drainB_two_a_add_d_ge (b : ℕ) : ∀ (a d a' d' : ℕ),
    drainB a b d = some (.D a' d') → 2 * a + 3 * b + d ≤ 2 * a' + d' := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d a' d' hdr
    rcases eq_or_ne b 0 with rfl | hb
    · rw [drainB] at hdr; simp at hdr; obtain ⟨rfl, rfl⟩ := hdr; omega
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, drainB_three_mul_add_one] at hdr
        split_ifs at hdr with ha0
        have h := ih j (by omega) (a - 1) (d + 6 * j + 7) a' d' hdr
        omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, drainB_three_mul_add_two] at hdr
        split_ifs at hdr with ha0
        · have h := ih j (by omega) 0 (d + 6 * j + 7) a' d' hdr
          omega
        · have h := ih (j + 1) (by omega) (a - 1) (d + 6 * j + 5) a' d' hdr
          omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, drainB_three_mul_add_three] at hdr
        have h := ih j (by omega) (a + 1) (d + 6 * j + 9) a' d' hdr
        omega

/-- Universal linear upper bound `d' ≤ d + 7 * b` across *all* `(a, b, d) ∈ ℕ³`. -/
theorem drainB_d_le_seven_mul (b : ℕ) : ∀ (a d a' d' : ℕ),
    drainB a b d = some (.D a' d') → d' ≤ d + 7 * b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d a' d' hdr
    rcases eq_or_ne b 0 with rfl | hb
    · rw [drainB] at hdr; simp at hdr; obtain ⟨rfl, rfl⟩ := hdr; omega
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, drainB_three_mul_add_one] at hdr
        split_ifs at hdr with ha0
        have h := ih j (by omega) (a - 1) (d + 6 * j + 7) a' d' hdr
        omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, drainB_three_mul_add_two] at hdr
        split_ifs at hdr with ha0
        · have h := ih j (by omega) 0 (d + 6 * j + 7) a' d' hdr
          omega
        · have h := ih (j + 1) (by omega) (a - 1) (d + 6 * j + 5) a' d' hdr
          omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, drainB_three_mul_add_three] at hdr
        have h := ih j (by omega) (a + 1) (d + 6 * j + 9) a' d' hdr
        omega

/-- Whenever `b ≤ a`, `drainB a b d` succeeds and satisfies `a ≤ a' + b`. -/
theorem drainB_eq_some_and_a_ge_sub_of_le (b : ℕ) : ∀ (a d : ℕ),
    b ≤ a → ∃ a' d' : ℕ, drainB a b d = some (.D a' d') ∧ a ≤ a' + b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d hle
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨a, d, by rw [drainB]; simp, by omega⟩
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        have ha0 : a ≠ 0 := by omega
        obtain ⟨a', d', hdr, ha'⟩ := ih j (by omega) (a - 1) (d + 6 * j + 7) (by omega)
        refine ⟨a', d', ?_, by omega⟩
        rw [hb_eq, drainB_three_mul_add_one]
        simp [ha0, hdr]
      · have hb_eq : b = 3 * j + 2 := by omega
        have ha0 : a ≠ 0 := by omega
        obtain ⟨a', d', hdr, ha'⟩ := ih (j + 1) (by omega) (a - 1) (d + 6 * j + 5) (by omega)
        refine ⟨a', d', ?_, by omega⟩
        rw [hb_eq, drainB_three_mul_add_two]
        simp [ha0, hdr]
      · have hb_eq : b = 3 * j + 3 := by omega
        obtain ⟨a', d', hdr, ha'⟩ := ih j (by omega) (a + 1) (d + 6 * j + 9) (by omega)
        refine ⟨a', d', ?_, by omega⟩
        rw [hb_eq, drainB_three_mul_add_three]
        exact hdr

theorem evenNext_cascade_monotone {s s' : EvenState}
    (hc : IsCascadeState s = true) (hn : evenNext s = some s') :
    evenMass s + 4 ≤ evenMass s' ∧ evenD s ≤ evenD s' := by
  rcases s with ⟨x, d⟩
  rcases s' with ⟨x', d'⟩
  dsimp [evenMass, evenD]
  dsimp [IsCascadeState] at hc
  dsimp [evenNext, drainBEven] at hn
  split_ifs at hn with h1 h2 h3 h4
  · simp [h1.1, h1.2] at hc
  · rcases hdr : drainB (2 * x - d - 5) (d + 3) 5 with _ | ⟨a', d''⟩
    · rw [hdr] at hn; cases hn
    · rw [hdr] at hn
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn
      have ha'_even := drainB_even (d + 3) (2 * x - d - 5) 5 a' d'' (by omega) hdr
      have hq := drainB_two_a_add_d_ge (d + 3) (2 * x - d - 5) 5 a' d'' hdr
      have hd := drainB_d_ge_three_mul (d + 3) (2 * x - d - 5) 5 a' d'' hdr
      omega
  · simp [h3] at hc; omega
  · rcases hdr : drainB (2 * x - d - 2) (d + 2) 2 with _ | ⟨a', d''⟩
    · rw [hdr] at hn; cases hn
    · rw [hdr] at hn
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn
      have ha'_even := drainB_even (d + 2) (2 * x - d - 2) 2 a' d'' (by omega) hdr
      have hq := drainB_two_a_add_d_ge (d + 2) (2 * x - d - 2) 2 a' d'' hdr
      have hd := drainB_d_ge_three_mul (d + 2) (2 * x - d - 2) 2 a' d'' hdr
      omega
  · have hd0 : d % 2 = 0 := by omega
    simp [hd0] at hc; omega

theorem cascadeRun_monotone (u s : EvenState) (h : cascadeRun u = some s) :
    evenMass u ≤ evenMass s ∧ evenD u ≤ evenD s := by
  induction hx : evenX u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    subst hx
    rw [cascadeRun] at h
    by_cases hc : IsCascadeState u = true
    · simp only [hc, ↓reduceDIte] at h
      rcases hn : evenNext u with _ | u'
      · rw [hn] at h; cases h
      · rw [hn] at h
        dsimp only at h
        have hlt := evenNext_cascade_x_lt hc hn
        obtain ⟨hm1, hd1⟩ := evenNext_cascade_monotone hc hn
        obtain ⟨hm2, hd2⟩ := ih (evenX u') hlt u' h rfl
        exact ⟨by omega, by omega⟩
    · simp [hc] at h
      subst h
      exact ⟨le_rfl, le_rfl⟩

/-- **Lemma (`LEM-ERA-TURNAROUND-BOUNDS`)**:
Across *every* Turnaround state `s₀` (`IsCascadeState s₀ = false`, including `x₀ = 0 ∧ d₀ % 2 = 1`
and arbitrary harmless underflows), if `eraNext s₀ = some s₁`, then:
- `evenMass s₀ + 3 * evenD s₀ + 10 ≤ 2 * evenMass s₁`,
- `3 * (evenMass s₀ - evenD s₀) ≤ 2 * evenD s₁`, and
- `2 * evenMass s₀ + 5 ≤ evenMass s₁ + evenD s₁`. -/
theorem eraNext_turnaround_bounds {s₀ s₁ : EvenState}
    (hturn : IsCascadeState s₀ = false) (hera : eraNext s₀ = some s₁) :
    evenMass s₀ + 3 * evenD s₀ + 10 ≤ 2 * evenMass s₁ ∧
    3 * (evenMass s₀ - evenD s₀) ≤ 2 * evenD s₁ ∧
    2 * evenMass s₀ + 5 ≤ evenMass s₁ + evenD s₁ := by
  unfold eraNext at hera
  rcases hn : evenNext s₀ with _ | u₁
  · rw [hn] at hera; cases hera
  · rw [hn] at hera
    dsimp only at hera
    obtain ⟨hm_cas, hd_cas⟩ := cascadeRun_monotone u₁ s₁ hera
    rcases s₀ with ⟨x₀, d₀⟩
    rcases u₁ with ⟨y₁, e₁⟩
    dsimp [evenMass, evenD] at hm_cas hd_cas ⊢
    dsimp [IsCascadeState] at hturn
    dsimp [evenNext, drainBEven] at hn
    have hu_bounds : (4 * x₀ + d₀) + 3 * d₀ + 10 ≤ 2 * (4 * y₁ + e₁) ∧
        3 * ((4 * x₀ + d₀) - d₀) ≤ 2 * e₁ := by
      split_ifs at hn with h1 h2 h3 h4
      · simp only [Option.some.injEq, EvenState.D.injEq] at hn
        omega
      · simp [h2.1] at hturn; omega
      · rcases hdr : drainB (d₀ + 4 - 2 * x₀) (2 * x₀ - 1) 3 with _ | ⟨a', d''⟩
        · rw [hdr] at hn; cases hn
        · rw [hdr] at hn
          simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn
          have hle_dx : 2 * x₀ ≤ d₀ + 3 := by simp [h3] at hturn; omega
          have ha'_even := drainB_even (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 a' d'' (by omega) hdr
          have hq := drainB_two_a_add_d_ge (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 a' d'' hdr
          have hd := drainB_d_ge_three_mul (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 a' d'' hdr
          omega
      · have hd0 : d₀ % 2 = 0 := by omega
        simp [hd0] at hturn; omega
      · rcases hdr : drainB (d₀ + 1 - 2 * x₀) (2 * x₀ + 1) 0 with _ | ⟨a', d''⟩
        · rw [hdr] at hn; cases hn
        · rw [hdr] at hn
          simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn
          have hle_dx : 2 * x₀ ≤ d₀ := by
            have hd0 : d₀ % 2 = 0 := by omega
            simp [hd0] at hturn; omega
          have ha'_even := drainB_even (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 a' d'' (by omega) hdr
          have hq := drainB_two_a_add_d_ge (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 a' d'' hdr
          have hd := drainB_d_ge_three_mul (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 a' d'' hdr
          omega
    omega

theorem turnaround_mass_le_three_d {s : EvenState} (hturn : IsCascadeState s = false) :
    evenMass s ≤ 3 * evenD s + 6 := by
  rcases s with ⟨x, d⟩
  dsimp [evenMass, evenD]
  dsimp [IsCascadeState] at hturn
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · simp [hd0] at hturn; omega
  · simp [hd1] at hturn; omega

/-- **Theorem (`THM-UNIVERSAL-2ERA-EXPONENTIAL-GROWTH`)**:
Sharp universal 2-era exponential growth bound across *all* Turnaround states `s₀` (valid even with
arbitrary harmless underflows): whenever `eraNext s₀ = some s₁` and `eraNext s₁ = some s₂`,
`3 * evenMass s₀ + 15 ≤ 2 * evenMass s₂`. -/
theorem eraNext_two_step_exponential_growth {s₀ s₁ s₂ : EvenState}
    (hturn₀ : IsCascadeState s₀ = false)
    (h₁ : eraNext s₀ = some s₁)
    (h₂ : eraNext s₁ = some s₂) :
    3 * evenMass s₀ + 15 ≤ 2 * evenMass s₂ := by
  have hturn₁ := eraNext_lands_in_turnaround h₁
  obtain ⟨_, _, hjoint₁⟩ := eraNext_turnaround_bounds hturn₀ h₁
  have hcone₁ := turnaround_mass_le_three_d hturn₁
  obtain ⟨hm₂, _, _⟩ := eraNext_turnaround_bounds hturn₁ h₂
  omega

/-- **Corollary (`COR-LOGARITHMIC-BACKWARD-ERA-DEPTH`)**:
Along any `2 * k`-era trajectory `s₀ → ... → s_{2k}` starting in the Turnaround cone (including
`evenStart = .D 0 7`), mass grows exponentially by `(3 / 2) ^ k`:
`3 ^ k * evenMass s₀ ≤ 2 ^ k * evenMass s_{2k}`. -/
theorem era_even_steps_exp_growth (k : ℕ) : ∀ {s₀ sk : EvenState},
    IsCascadeState s₀ = false →
    (Option.bind · eraNext)^[2 * k] (some s₀) = some sk →
    3 ^ k * evenMass s₀ ≤ 2 ^ k * evenMass sk := by
  induction k with
  | zero =>
    intro s₀ sk _ h
    simp only [Nat.mul_zero, Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simp
  | succ k ih =>
    intro s₀ sk hturn₀ h
    have hsplit : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hsplit, Function.iterate_add_apply] at h
    have hnone_iter : ∀ n, (fun x => Option.bind x eraNext)^[n] none = none := by
      intro n; induction n with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    rcases h1 : eraNext s₀ with _ | s₁
    · rw [Function.iterate_succ_apply, Option.bind_some, h1,
        Function.iterate_succ_apply, Option.bind_none, hnone_iter] at h
      simp at h
    · have hturn₁ := eraNext_lands_in_turnaround h1
      rcases h2 : eraNext s₁ with _ | s₂
      · rw [Function.iterate_succ_apply, Option.bind_some, h1,
          Function.iterate_succ_apply, Option.bind_some, h2, hnone_iter] at h
        simp at h
      · have hturn₂ := eraNext_lands_in_turnaround h2
        rw [Function.iterate_succ_apply, Option.bind_some, h1,
          Function.iterate_succ_apply, Option.bind_some, h2] at h
        have hstep12 := eraNext_two_step_exponential_growth hturn₀ h1 h2
        have hrec := ih hturn₂ h
        calc 3 ^ (k + 1) * evenMass s₀
            = 3 ^ k * (3 * evenMass s₀) := by rw [pow_succ']; ring
          _ ≤ 3 ^ k * (2 * evenMass s₂) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (3 ^ k * evenMass s₂) := by ring
          _ ≤ 2 * (2 ^ k * evenMass sk) := Nat.mul_le_mul_left _ hrec
          _ = 2 ^ (k + 1) * evenMass sk := by rw [pow_succ']; ring

/-! ## 4. Universal 2D Halting Density & Unconditional Impossibility of Two-DFA CTL Certificates -/

private theorem drainB_haltGadget (a : ℕ) : ∀ (J d : ℕ),
    drainB a (3 ^ (a + 1) * J + (3 ^ (a + 1) - 1) / 2) d = none := by
  induction a with
  | zero =>
    intro J d
    have heq : 3 ^ 1 * J + (3 ^ 1 - 1) / 2 = 3 * J + 1 := by omega
    rw [heq, drainB_three_mul_add_one]
    simp
  | succ a ih =>
    intro J d
    have hp := pow3_pos_ga (a + 1)
    have hodd := pow3_odd_ga (a + 1)
    have h1 : 3 ^ (a + 2) * J = 3 * (3 ^ (a + 1) * J) := by rw [pow_succ']; ring
    have h2 : (3 ^ (a + 2) - 1) / 2 = 3 * ((3 ^ (a + 1) - 1) / 2) + 1 := by
      have : 3 ^ (a + 2) = 3 * 3 ^ (a + 1) := pow_succ' 3 (a + 1)
      omega
    have heq : 3 ^ (a + 2) * J + (3 ^ (a + 2) - 1) / 2 =
        3 * (3 ^ (a + 1) * J + (3 ^ (a + 1) - 1) / 2) + 1 := by omega
    rw [heq, drainB_three_mul_add_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact ih J _

/-- Prepending any `3 ^ v` congruence class `r` to the universal halting gadget when `v ≤ a`. -/
theorem exists_halt_mod_pow3 (v : ℕ) : ∀ (a r : ℕ), v ≤ a →
    ∃ W R₀ : ℕ, v ≤ W ∧ R₀ % 3 ^ v = r % 3 ^ v ∧
      ∀ J d : ℕ, drainB a (3 ^ W * J + R₀) d = none := by
  induction v with
  | zero =>
    intro a r _
    exact ⟨a + 1, (3 ^ (a + 1) - 1) / 2, Nat.zero_le _, by simp [Nat.mod_one], drainB_haltGadget a⟩
  | succ v ih =>
    intro a r hva
    have hpv := pow3_pos_ga v
    have hpv1 : 3 ^ (v + 1) = 3 * 3 ^ v := pow_succ' 3 v
    set r₀ := r % 3 ^ (v + 1)
    have hr₀_lt_pow : r₀ < 3 ^ (v + 1) := Nat.mod_lt r (pow3_pos_ga (v + 1))
    have hr₀_lt : r₀ < 3 * 3 ^ v := by omega
    rcases eq_or_ne r₀ 0 with hr0 | hr_pos
    · obtain ⟨W', R', hW', hR', hhalt'⟩ := ih (a + 1) (3 ^ v - 1) (by omega)
      have hmod' : R' % 3 ^ v = 3 ^ v - 1 := by
        rw [hR', Nat.mod_eq_of_lt (by omega)]
      refine ⟨W' + 1, 3 * R' + 3, by omega, ?_, ?_⟩
      · have hdiv := Nat.div_add_mod R' (3 ^ v)
        have hmul : 3 * (3 ^ v * (R' / 3 ^ v)) + 3 * 3 ^ v =
            3 ^ (v + 1) * (R' / 3 ^ v + 1) := by rw [pow_succ']; ring
        have hR_eq : 3 * R' + 3 = 3 ^ (v + 1) * (R' / 3 ^ v + 1) := by omega
        rw [hR_eq, Nat.mul_mod_right]
        exact hr0.symm
      · intro J d
        have heq : 3 ^ (W' + 1) * J + (3 * R' + 3) = 3 * (3 ^ W' * J + R') + 3 := by
          rw [pow_succ']; ring
        rw [heq, drainB_three_mul_add_three]
        exact hhalt' J _
    · set j₀ := (r₀ - 1) / 3
      have hj₀_lt : j₀ < 3 ^ v := by omega
      have ha_ne0 : a ≠ 0 := by omega
      have hlt3 : (r₀ - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      rcases hrem : (r₀ - 1) % 3 with _ | _ | _
      · obtain ⟨W', R', hW', hR', hhalt'⟩ := ih (a - 1) j₀ (by omega)
        have hmod' : R' % 3 ^ v = j₀ := by rw [hR', Nat.mod_eq_of_lt hj₀_lt]
        refine ⟨W' + 1, 3 * R' + 1, by omega, ?_, ?_⟩
        · have hdiv := Nat.div_add_mod R' (3 ^ v)
          have hmul : 3 * (3 ^ v * (R' / 3 ^ v)) = 3 ^ (v + 1) * (R' / 3 ^ v) := by
            rw [pow_succ']; ring
          have hR_eq : 3 * R' + 1 = 3 ^ (v + 1) * (R' / 3 ^ v) + r₀ := by omega
          have h1 : (3 ^ (v + 1) * (R' / 3 ^ v) + r₀) % 3 ^ (v + 1) = r₀ := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀_lt_pow]
          exact hR_eq ▸ h1
        · intro J d
          have heq : 3 ^ (W' + 1) * J + (3 * R' + 1) = 3 * (3 ^ W' * J + R') + 1 := by
            rw [pow_succ']; ring
          rw [heq, drainB_three_mul_add_one]
          simp only [ha_ne0, ↓reduceIte]
          exact hhalt' J _
      · obtain ⟨W', R', hW', hR', hhalt'⟩ := ih (a - 1) (j₀ + 1) (by omega)
        set R'' := R' + 3 ^ W'
        have hR''_ge : 3 ^ v ≤ R'' := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hW'
          omega
        have hR''_mod : R'' % 3 ^ v = (j₀ + 1) % 3 ^ v := by
          dsimp [R'']
          have hpow_dvd : 3 ^ v ∣ 3 ^ W' := Nat.pow_dvd_pow 3 hW'
          obtain ⟨k, hk⟩ := hpow_dvd
          rw [hk, Nat.add_mul_mod_self_left, hR']
        refine ⟨W' + 1, 3 * (R'' - 1) + 2, by omega, ?_, ?_⟩
        · have hdiv := Nat.div_add_mod R'' (3 ^ v)
          by_cases hj1 : j₀ + 1 < 3 ^ v
          · rw [Nat.mod_eq_of_lt hj1] at hR''_mod
            have hmul : 3 * (3 ^ v * (R'' / 3 ^ v)) = 3 ^ (v + 1) * (R'' / 3 ^ v) := by
              rw [pow_succ']; ring
            have hR_eq : 3 * (R'' - 1) + 2 = 3 ^ (v + 1) * (R'' / 3 ^ v) + r₀ := by omega
            have h1 : (3 ^ (v + 1) * (R'' / 3 ^ v) + r₀) % 3 ^ (v + 1) = r₀ := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀_lt_pow]
            exact hR_eq ▸ h1
          · have hj_eq : j₀ + 1 = 3 ^ v := by omega
            rw [hj_eq, Nat.mod_self] at hR''_mod
            have hq_pos : 1 ≤ R'' / 3 ^ v := by
              rcases hq0 : R'' / 3 ^ v with _ | q'
              · rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
                omega
              · omega
            set q' := R'' / 3 ^ v - 1
            have hq_eq : R'' / 3 ^ v = q' + 1 := by dsimp [q']; omega
            have hmul : 3 * (3 ^ v * (R'' / 3 ^ v)) =
                3 ^ (v + 1) * q' + 3 * 3 ^ v := by
              rw [hq_eq, pow_succ']; ring
            have hR_eq : 3 * (R'' - 1) + 2 = 3 ^ (v + 1) * q' + r₀ := by omega
            have h1 : (3 ^ (v + 1) * q' + r₀) % 3 ^ (v + 1) = r₀ := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀_lt_pow]
            exact hR_eq ▸ h1
        · intro J d
          have hmJ : 3 ^ (W' + 1) * J = 3 * (3 ^ W' * J) := by rw [pow_succ']; ring
          have hR1 : 1 ≤ R'' := by omega
          have heq : 3 ^ (W' + 1) * J + (3 * (R'' - 1) + 2) =
              3 * (3 ^ W' * J + R'' - 1) + 2 := by omega
          have hmJ1 : 3 ^ W' * (J + 1) = 3 ^ W' * J + 3 ^ W' := by ring
          have hsub : 3 ^ W' * J + R'' - 1 + 1 = 3 ^ W' * (J + 1) + R' := by
            dsimp [R'']; omega
          rw [heq, drainB_three_mul_add_two]
          simp only [ha_ne0, ↓reduceIte, hsub]
          exact hhalt' (J + 1) _
      · obtain ⟨W', R', hW', hR', hhalt'⟩ := ih (a + 1) j₀ (by omega)
        have hmod' : R' % 3 ^ v = j₀ := by rw [hR', Nat.mod_eq_of_lt hj₀_lt]
        refine ⟨W' + 1, 3 * R' + 3, by omega, ?_, ?_⟩
        · have hdiv := Nat.div_add_mod R' (3 ^ v)
          have hmul : 3 * (3 ^ v * (R' / 3 ^ v)) = 3 ^ (v + 1) * (R' / 3 ^ v) := by
            rw [pow_succ']; ring
          have hR_eq : 3 * R' + 3 = 3 ^ (v + 1) * (R' / 3 ^ v) + r₀ := by omega
          have h1 : (3 ^ (v + 1) * (R' / 3 ^ v) + r₀) % 3 ^ (v + 1) = r₀ := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀_lt_pow]
          exact hR_eq ▸ h1
        · intro J d
          have heq : 3 ^ (W' + 1) * J + (3 * R' + 3) = 3 * (3 ^ W' * J + R') + 3 := by
            rw [pow_succ']; ring
          rw [heq, drainB_three_mul_add_three]
          exact hhalt' J _

private def gaAllDistinct : List ℕ → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ gaAllDistinct xs

private theorem gaLength_erase_of_mem {a : ℕ} : ∀ {l : List ℕ},
    a ∈ l → l.length = (l.erase a).length + 1
  | [], h => nomatch h
  | b :: bs, h => by
    rw [List.erase_cons]
    by_cases hab : b == a
    · simp [hab]
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hne : a ≠ b := by intro heq; subst heq; simp at hab
      rcases List.mem_cons.mp h with rfl | hm
      · exact absurd rfl hne
      · have ih := gaLength_erase_of_mem hm; omega

private theorem gaMem_erase_of_ne {a x : ℕ} (hne : x ≠ a) : ∀ {l : List ℕ},
    x ∈ l → x ∈ l.erase a
  | [], h => nomatch h
  | b :: bs, h => by
    rw [List.erase_cons]
    by_cases hab : b == a
    · simp only [hab, ↓reduceIte]
      have hba : b = a := beq_iff_eq.mp hab
      rcases List.mem_cons.mp h with rfl | hm
      · exact absurd hba hne
      · exact hm
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (gaMem_erase_of_ne hne hm)

private theorem gaLength_le_of_allDistinct_subset : ∀ (s t : List ℕ),
    gaAllDistinct s → (∀ x ∈ s, x ∈ t) → s.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | a :: s', t, ⟨hnotmem, hdist⟩, hsub => by
    have ha : a ∈ t := hsub a (List.mem_cons_self ..)
    have hlen : t.length = (t.erase a).length + 1 := gaLength_erase_of_mem ha
    have hsub' : ∀ x ∈ s', x ∈ t.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnotmem (h ▸ hx)
      exact gaMem_erase_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have ih := gaLength_le_of_allDistinct_subset s' (t.erase a) hdist hsub'
    simp only [List.length_cons]; omega

private def gaDescMap (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => f k :: gaDescMap f k

private theorem gaDescMap_length (f : ℕ → ℕ) : ∀ n, (gaDescMap f n).length = n
  | 0 => rfl
  | k + 1 => by simp [gaDescMap, gaDescMap_length f k]

private theorem gaMem_descMap_iff {f : ℕ → ℕ} {x : ℕ} :
    ∀ {n}, x ∈ gaDescMap f n ↔ ∃ i < n, f i = x
  | 0 => by simp [gaDescMap]
  | k + 1 => by
    simp only [gaDescMap, List.mem_cons, gaMem_descMap_iff]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_ne i k with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem gaDescMap_allDistinct_of_inj {f : ℕ → ℕ} : ∀ {n : ℕ},
    (∀ i j, i < j → j < n → f i ≠ f j) → gaAllDistinct (gaDescMap f n)
  | 0, _ => trivial
  | k + 1, hinj => by
    refine ⟨?_, gaDescMap_allDistinct_of_inj (fun i j hij hjk => hinj i j hij (by omega))⟩
    intro hmem
    obtain ⟨i, hik, heq⟩ := gaMem_descMap_iff.mp hmem
    exact hinj i k hik (by omega) heq

/-- Pigeonhole principle on `ℕ → ℕ` with bounded range `< n`. -/
private theorem gaPigeonhole {n : ℕ} (f : ℕ → ℕ) (hb : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  by_contra hnone
  have hinj : ∀ i j, i < j → j < n + 1 → f i ≠ f j := by
    intro i j hij hj heq
    exact hnone ⟨i, j, hij, by omega, heq⟩
  have hdist := gaDescMap_allDistinct_of_inj hinj
  have hsub : ∀ x ∈ gaDescMap f (n + 1), x ∈ List.range n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := gaMem_descMap_iff.mp hx
    exact List.mem_range.mpr (hb i (by omega))
  have hlen := gaLength_le_of_allDistinct_subset (gaDescMap f (n + 1)) (List.range n) hdist hsub
  rw [gaDescMap_length, List.length_range] at hlen
  omega

private theorem gaMod_eq_imp_dvd_sub {a b Q : ℕ} (hle : a ≤ b) (hmod : a % Q = b % Q) :
    Q ∣ (b - a) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp at hmod; subst hmod; simp
  · have ha := (Nat.div_add_mod a Q).symm
    have hb := (Nat.div_add_mod b Q).symm
    have hrem_lt : b % Q < Q := Nat.mod_lt b (by omega)
    have hdiv_le : a / Q ≤ b / Q := by
      by_contra hgt
      have h1 : b / Q + 1 ≤ a / Q := by omega
      have hmul : Q * (b / Q + 1) ≤ Q * (a / Q) := Nat.mul_le_mul_left Q h1
      have hexp : Q * (b / Q + 1) = Q * (b / Q) + Q := by ring
      omega
    refine ⟨b / Q - a / Q, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hmul_le : Q * (a / Q) ≤ Q * (b / Q) := Nat.mul_le_mul_left Q hdiv_le
    omega

private theorem gaStrip3 : ∀ (M : ℕ), 1 ≤ M → ∃ v Q : ℕ, M = 3 ^ v * Q ∧ 1 ≤ Q ∧ Q % 3 ≠ 0 := by
  intro M hM
  induction M using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm3 : m % 3 = 0
    · obtain ⟨v, Q, heq, hQ1, hQ3⟩ := ih (m / 3) (by omega) (by omega)
      refine ⟨v + 1, Q, ?_, hQ1, hQ3⟩
      calc m = 3 * (m / 3) := by omega
        _ = 3 * (3 ^ v * Q) := by rw [heq]
        _ = 3 ^ (v + 1) * Q := by rw [pow_succ']; ring
    · exact ⟨0, m, by simp, hM, hm3⟩

private theorem gaCoprime_three_pow {Q : ℕ} (hQ3 : Q % 3 ≠ 0) :
    ∀ u : ℕ, Nat.Coprime Q (3 ^ u)
  | 0 => Nat.coprime_one_right Q
  | u + 1 => by
    rw [Nat.pow_succ]
    refine Nat.Coprime.mul_right (gaCoprime_three_pow hQ3 u) ?_
    rw [Nat.Coprime]
    have hd3 : Nat.gcd Q 3 ∣ 3 := Nat.gcd_dvd_right Q 3
    have hdQ : Nat.gcd Q 3 ∣ Q := Nat.gcd_dvd_left Q 3
    have hle : Nat.gcd Q 3 ≤ 3 := Nat.le_of_dvd (by decide) hd3
    have hpos : 1 ≤ Nat.gcd Q 3 := Nat.gcd_pos_of_pos_right Q (by decide)
    rcases (by omega : Nat.gcd Q 3 = 1 ∨ Nat.gcd Q 3 = 2 ∨ Nat.gcd Q 3 = 3) with h1 | h2 | h3
    · exact h1
    · rw [h2] at hd3; rcases hd3 with ⟨k, hk⟩; omega
    · rw [h3] at hdQ; rcases hdQ with ⟨q, hq⟩; omega

/-- Solve `(3 ^ W * J + R₀) % Q = target % Q` with `J ≥ B` when `1 ≤ Q` and `Q % 3 ≠ 0`. -/
private theorem exists_mul_pow3_congr {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ3 : Q % 3 ≠ 0)
    (W R₀ target B : ℕ) :
    ∃ J : ℕ, B ≤ J ∧ (3 ^ W * J + R₀) % Q = target % Q := by
  let f : ℕ → ℕ := fun t => (3 ^ W * t + R₀) % Q
  have hex_lt : ∃ t < Q, f t = target % Q := by
    by_contra hnone
    have hinj : ∀ i j, i < j → j < Q → f i ≠ f j := by
      intro i j hij hjQ heq
      have hle : 3 ^ W * i + R₀ ≤ 3 ^ W * j + R₀ := by
        have := Nat.mul_le_mul_left (3 ^ W) (Nat.le_of_lt hij); omega
      have hdvd := gaMod_eq_imp_dvd_sub hle heq
      have hsub : (3 ^ W * j + R₀) - (3 ^ W * i + R₀) = 3 ^ W * (j - i) := by
        have : 3 ^ W * i ≤ 3 ^ W * j := Nat.mul_le_mul_left (3 ^ W) (Nat.le_of_lt hij)
        have hdist : 3 ^ W * (j - i) = 3 ^ W * j - 3 ^ W * i := Nat.mul_sub_left_distrib _ _ _
        omega
      rw [hsub] at hdvd
      have hdvd_ji := (gaCoprime_three_pow hQ3 W).dvd_of_dvd_mul_left hdvd
      have hle_Q : Q ≤ j - i := Nat.le_of_dvd (by omega) hdvd_ji
      omega
    have hdist := gaDescMap_allDistinct_of_inj hinj
    have hsub : ∀ x ∈ gaDescMap f Q, x ∈ (List.range Q).erase (target % Q) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := gaMem_descMap_iff.mp hx
      have hne : f t ≠ target % Q := fun h => hnone ⟨t, ht, h⟩
      exact gaMem_erase_of_ne hne (List.mem_range.mpr (Nat.mod_lt _ hQ1))
    have hlen := gaLength_le_of_allDistinct_subset (gaDescMap f Q)
      ((List.range Q).erase (target % Q)) hdist hsub
    have herase := gaLength_erase_of_mem (List.mem_range.mpr (Nat.mod_lt target hQ1))
    rw [gaDescMap_length] at hlen
    rw [List.length_range] at herase
    omega
  obtain ⟨t, _, ht⟩ := hex_lt
  refine ⟨t + B * Q, by nlinarith [hQ1], ?_⟩
  have hmul_eq : 3 ^ W * (t + B * Q) + R₀ = (3 ^ W * t + R₀) + (3 ^ W * B) * Q := by ring
  rw [hmul_eq, Nat.add_mul_mod_self_right]
  exact ht

private theorem eq_of_mod_pow3_and_coprime {a b v Q : ℕ}
    (hcop : Nat.Coprime Q (3 ^ v))
    (hm3 : a % 3 ^ v = b % 3 ^ v)
    (hmQ : a % Q = b % Q) :
    a % (3 ^ v * Q) = b % (3 ^ v * Q) := by
  by_cases hle : a ≤ b
  · have hd3 : 3 ^ v ∣ (b - a) := gaMod_eq_imp_dvd_sub hle hm3
    have hdQ : Q ∣ (b - a) := gaMod_eq_imp_dvd_sub hle hmQ
    have hd_prod : Q * 3 ^ v ∣ (b - a) := hcop.mul_dvd_of_dvd_of_dvd hdQ hd3
    obtain ⟨k, hk⟩ := hd_prod
    have hcomm : Q * 3 ^ v * k = k * (3 ^ v * Q) := by ring
    have hb_eq : b = a + k * (3 ^ v * Q) := by omega
    rw [hb_eq, Nat.add_mul_mod_self_right]
  · have hle' : b ≤ a := by omega
    have hd3 : 3 ^ v ∣ (a - b) := gaMod_eq_imp_dvd_sub hle' hm3.symm
    have hdQ : Q ∣ (a - b) := gaMod_eq_imp_dvd_sub hle' hmQ.symm
    have hd_prod : Q * 3 ^ v ∣ (a - b) := hcop.mul_dvd_of_dvd_of_dvd hdQ hd3
    obtain ⟨k, hk⟩ := hd_prod
    have hcomm : Q * 3 ^ v * k = k * (3 ^ v * Q) := by ring
    have ha_eq : a = b + k * (3 ^ v * Q) := by omega
    rw [ha_eq, Nat.add_mul_mod_self_right]

/-- **Theorem (`THM-HALT1-DENSE-MOD2D`)**:
For *every* modulus `M ≥ 1`, *every* residue pair `(rx, rd) ∈ ℕ²`, and *every* threshold `N : ℕ`,
there exist `x ≥ N` and `d ≥ N` such that `x % M = rx % M`, `d % M = rd % M`, and
`evenNext (.D x d) = none`. -/
theorem halt1_dense_mod2D {M : ℕ} (hM : 1 ≤ M) (rx rd N : ℕ) :
    ∃ x d : ℕ, N ≤ x ∧ N ≤ d ∧ x % M = rx % M ∧ d % M = rd % M ∧
      evenNext (.D x d) = none := by
  set M2 := 2 * M
  have hM2 : 1 ≤ M2 := by omega
  obtain ⟨v, Q, hM2_eq, hQ1, hQ3⟩ := gaStrip3 M2 hM2
  set d₀ := rd % M
  have hd₀_lt_M : d₀ < M := Nat.mod_lt rd hM
  set ca := if d₀ % 2 = 0 then 2 else 5
  set cb := if d₀ % 2 = 0 then 2 else 3
  have hpar_dc : (d₀ + ca) % 2 = 0 := by dsimp [ca]; split_ifs <;> omega
  set baseHalf := (d₀ + ca) / 2
  set remK := (rx % M + M - baseHalf % M) % M
  set k := remK + (v + 1) * M
  have hk_ge_v : v ≤ 2 * k := by dsimp [k]; nlinarith [hM]
  obtain ⟨W, R₀, hW_ge_v, hR₀_mod3, hhalt_gad⟩ := exists_halt_mod_pow3 v (2 * k) (d₀ + cb) hk_ge_v
  obtain ⟨J, hJ_ge, hJ_modQ⟩ :=
    exists_mul_pow3_congr hQ1 hQ3 W R₀ (d₀ + cb) (2 * N + M2 + cb + 10)
  set B := 3 ^ W * J + R₀
  have hB_ge : M2 + cb + 2 * N + 10 ≤ B := by
    have hpW := pow3_pos_ga W
    dsimp [B]
    nlinarith
  have hB_mod3 : B % 3 ^ v = (d₀ + cb) % 3 ^ v := by
    dsimp [B]
    obtain ⟨u, hu⟩ := Nat.pow_dvd_pow 3 hW_ge_v
    rw [hu, show 3 ^ v * u * J + R₀ = R₀ + u * J * 3 ^ v by ring,
      Nat.add_mul_mod_self_right, hR₀_mod3]
  have hB_modM2 : B % M2 = (d₀ + cb) % M2 := by
    rw [hM2_eq]
    exact eq_of_mod_pow3_and_coprime (gaCoprime_three_pow hQ3 v) hB_mod3 hJ_modQ
  set d := B - cb
  have hd_add : d + cb = B := by omega
  have hd_ge_d₀ : d₀ + cb ≤ d + cb := by dsimp [M2] at hB_ge; omega
  have hdvd_d : M2 ∣ (d - d₀) := by
    have hdvd1 := gaMod_eq_imp_dvd_sub hd_ge_d₀ (hd_add ▸ hB_modM2).symm
    have hsub_eq : (d + cb) - (d₀ + cb) = d - d₀ := by omega
    rwa [hsub_eq] at hdvd1
  obtain ⟨t, hdt_sub⟩ := hdvd_d
  have hd_t : d = d₀ + t * (2 * M) := by
    have hle0 : d₀ ≤ d := by omega
    have hmul_comm : M2 * t = t * (2 * M) := by dsimp [M2]; ring
    omega
  have hpar_dca : (d + ca) % 2 = 0 := by
    rw [hd_t]
    have hrew : d₀ + t * (2 * M) + ca = (d₀ + ca) + 2 * (t * M) := by ring
    rw [hrew]
    omega
  set x := (d + ca) / 2 + k
  have hx2 : 2 * x = d + ca + 2 * k := by
    dsimp [x]
    omega
  have hd_ge_N : N ≤ d := by dsimp [M2] at hB_ge; omega
  refine ⟨x, d, by omega, hd_ge_N, ?_, ?_, ?_⟩
  · have hx_eq : x = baseHalf + remK + (t + v + 1) * M := by
      dsimp [x, k, baseHalf]
      rw [hd_t]
      have hrew : d₀ + t * (2 * M) + ca = (d₀ + ca) + 2 * (t * M) := by ring
      rw [hrew, Nat.add_mul_div_left (d₀ + ca) (t * M) (by decide : 0 < 2)]
      ring
    rw [hx_eq, Nat.add_mul_mod_self_right]
    dsimp [remK]
    have hb_mod : baseHalf = M * (baseHalf / M) + baseHalf % M := (Nat.div_add_mod baseHalf M).symm
    have hrx_lt : rx % M < M := Nat.mod_lt rx hM
    have hbh_lt : baseHalf % M < M := Nat.mod_lt baseHalf hM
    by_cases hcmp : baseHalf % M ≤ rx % M
    · have hrem_eq : (rx % M + M - baseHalf % M) % M = rx % M - baseHalf % M := by
        have heq : rx % M + M - baseHalf % M = (rx % M - baseHalf % M) + M * 1 := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hrem_eq]
      have hsum : baseHalf + (rx % M - baseHalf % M) = rx % M + M * (baseHalf / M) := by omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrx_lt]
    · have hrem_eq : (rx % M + M - baseHalf % M) % M = rx % M + M - baseHalf % M :=
        Nat.mod_eq_of_lt (by omega)
      rw [hrem_eq]
      have hmul_succ : M * (baseHalf / M + 1) = M * (baseHalf / M) + M := by ring
      have hsum : baseHalf + (rx % M + M - baseHalf % M) = rx % M + M * (baseHalf / M + 1) := by
        omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrx_lt]
  · rw [hd_t]
    have heq : d₀ + t * (2 * M) = d₀ + (2 * t) * M := by ring
    rw [heq, Nat.add_mul_mod_self_right]
    dsimp [d₀]
    exact Nat.mod_mod rd M
  · have hd_par : d % 2 = d₀ % 2 := by
      rw [hd_t]
      have hrew : d₀ + t * (2 * M) = d₀ + 2 * (t * M) := by ring
      rw [hrew]; omega
    have hx_pos : 1 ≤ x := by omega
    dsimp [evenNext, drainBEven]
    rcases Nat.mod_two_eq_zero_or_one d₀ with hd0_even | hd0_odd
    · have hca : ca = 2 := by dsimp [ca]; simp [hd0_even]
      have hcb : cb = 2 := by dsimp [cb]; simp [hd0_even]
      have hd_even : d % 2 = 0 := by omega
      split_ifs with h1 h2 h3 h4
      · omega
      · omega
      · omega
      · have hsub : 2 * x - d - 2 = 2 * k := by omega
        have hadd : d + 2 = 3 ^ W * J + R₀ := by dsimp [B] at hd_add; omega
        rw [hsub, hadd, hhalt_gad J 2]
        rfl
      · omega
    · have hca : ca = 5 := by dsimp [ca]; simp [hd0_odd]
      have hcb : cb = 3 := by dsimp [cb]; simp [hd0_odd]
      have hd_odd : d % 2 = 1 := by omega
      split_ifs with h1 h2
      · omega
      · have hsub : 2 * x - d - 5 = 2 * k := by omega
        have hadd : d + 3 = 3 ^ W * J + R₀ := by dsimp [B] at hd_add; omega
        rw [hsub, hadd, hhalt_gad J 5]
        rfl
      · omega

/-! ### Finite-DFA Pumping & Unbounded Joint Orbit Coordinates -/

private theorem fin_iterate_periodic {n : ℕ} [NeZero n] (g : Fin n → Fin n) (q₀ : Fin n) :
    ∃ P : ℕ, 1 ≤ P ∧ ∀ k₁ k₂ : ℕ, n ≤ k₁ → n ≤ k₂ → k₁ % P = k₂ % P →
      g^[k₁] q₀ = g^[k₂] q₀ := by
  obtain ⟨i, j, hij, hjn, hval⟩ := gaPigeonhole (fun m => (g^[m] q₀).val)
    (fun m _ => (g^[m] q₀).isLt)
  have hgeq : g^[i] q₀ = g^[j] q₀ := Fin.ext hval
  let P := j - i
  have hP1 : 1 ≤ P := by omega
  have hstepP : ∀ m : ℕ, i ≤ m → g^[m + P] q₀ = g^[m] q₀ := by
    intro m hm
    have heq1 : m + P = (m - i) + j := by omega
    have heq2 : (m - i) + i = m := by omega
    rw [heq1, Function.iterate_add_apply, ← hgeq, ← Function.iterate_add_apply, heq2]
  have hmulP : ∀ (t m : ℕ), i ≤ m → g^[m + P * t] q₀ = g^[m] q₀ := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t iht =>
      intro m hm
      have heq : m + P * (t + 1) = (m + P * t) + P := by ring
      rw [heq, hstepP (m + P * t) (by omega), iht m hm]
  refine ⟨P, hP1, ?_⟩
  intro k₁ k₂ hk₁ hk₂ hmod
  by_cases hle : k₁ ≤ k₂
  · obtain ⟨t, ht⟩ := gaMod_eq_imp_dvd_sub hle hmod
    have hk₂_eq : k₂ = k₁ + P * t := by omega
    rw [hk₂_eq, hmulP t k₁ (by omega)]
  · obtain ⟨t, ht⟩ := gaMod_eq_imp_dvd_sub (by omega : k₂ ≤ k₁) hmod.symm
    have hk₁_eq : k₁ = k₂ + P * t := by omega
    rw [hk₁_eq, hmulP t k₂ (by omega)]

private theorem cascadeRun_exists_last_cascade (u s : EvenState)
    (hc : IsCascadeState u = true) (hcr : cascadeRun u = some s) :
    ∃ v : EvenState, CollatzReachesStar evenNext u v ∧
      IsCascadeState v = true ∧ evenNext v = some s := by
  induction hx : evenX u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    subst hx
    rw [cascadeRun] at hcr
    simp only [hc, ↓reduceDIte] at hcr
    rcases hn : evenNext u with _ | u'
    · rw [hn] at hcr; cases hcr
    · rw [hn] at hcr
      dsimp only at hcr
      by_cases hc' : IsCascadeState u' = true
      · obtain ⟨v, hreach, hcv, hnv⟩ := ih (evenX u') (evenNext_cascade_x_lt hc hn) u' hc' hcr rfl
        exact ⟨v, CollatzReachesStar.head hn hreach, hcv, hnv⟩
      · rw [cascadeRun] at hcr
        simp [hc'] at hcr
        subst hcr
        exact ⟨u, CollatzReachesStar.refl evenNext u, hc, hn⟩

private theorem era_step_reaches_even {s s' : EvenState} (h : eraNext s = some s') :
    CollatzReachesStar evenNext s s' := by
  unfold eraNext at h
  rcases hn : evenNext s with _ | u₁
  · rw [hn] at h; cases h
  · rw [hn] at h
    dsimp only at h
    have hspec := cascadeRun_spec u₁
    rw [h] at hspec
    exact CollatzReachesStar.head hn hspec.1

private theorem collatzReachesStar_trans {f : EvenState → Option EvenState}
    {a b c : EvenState} (h1 : CollatzReachesStar f a b) (h2 : CollatzReachesStar f b c) :
    CollatzReachesStar f a c := by
  rcases h1 with ⟨n1, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  refine ⟨n2 + n1, ?_⟩
  unfold CollatzReachesIn at hn1 hn2 ⊢
  rw [Function.iterate_add_apply, hn1, hn2]

private theorem era_nonhalt_reaches_large_mass (hnh : ¬ CollatzHalts eraNext evenStart) :
    ∀ k : ℕ, ∃ sk : EvenState,
      (Option.bind · eraNext)^[k] (some evenStart) = some sk ∧
      CollatzReachesStar evenNext evenStart sk ∧
      IsCascadeState sk = false ∧
      2 * k + 7 ≤ evenMass sk := by
  intro k
  induction k with
  | zero =>
    exact ⟨evenStart, rfl, CollatzReachesStar.refl evenNext evenStart, by decide, by decide⟩
  | succ k ihk =>
    obtain ⟨sk, hsk, hrk, htk, hmk⟩ := ihk
    rcases hnext : eraNext sk with _ | sk'
    · exfalso
      apply hnh
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hsk, Option.bind_some, hnext]
      rfl
    · have hturn' := eraNext_lands_in_turnaround hnext
      obtain ⟨_, _, hb3⟩ := eraNext_turnaround_bounds htk hnext
      have hd_le_m : evenD sk' ≤ evenMass sk' := by
        rcases sk' with ⟨x', d'⟩; dsimp [evenD, evenMass]; omega
      refine ⟨sk', ?_, collatzReachesStar_trans hrk (era_step_reaches_even hnext), hturn', by omega⟩
      rw [Function.iterate_succ_apply', hsk, Option.bind_some, hnext]

/-- If `eraNext` never halts from `evenStart`, the `evenNext` trajectory reaches configurations
`.D x d` with both `x ≥ B` and `d ≥ B` for every `B : ℕ`. -/
theorem orbit_reaches_large_both_of_nonhalt
    (hnh_era : ¬ CollatzHalts eraNext evenStart) (B : ℕ) :
    ∃ x d : ℕ, B ≤ x ∧ B ≤ d ∧ CollatzReachesStar evenNext evenStart (.D x d) := by
  obtain ⟨sm, hiter, hreach, hturn, hmass⟩ :=
    era_nonhalt_reaches_large_mass hnh_era (100 * B + 200)
  rcases sm with ⟨x₀, d₀⟩
  have hcone₀ := turnaround_mass_le_three_d hturn
  dsimp [evenMass, evenD] at hmass hcone₀
  have hd₀_ge : 66 * B + 130 ≤ d₀ := by omega
  by_cases hxB : B ≤ x₀
  · exact ⟨x₀, d₀, hxB, by omega, hreach⟩
  · rcases hera : eraNext (.D x₀ d₀) with _ | s₁
    · exfalso
      apply hnh_era
      refine ⟨100 * B + 200 + 1, ?_⟩
      rw [Function.iterate_succ_apply', hiter, Option.bind_some, hera]
      rfl
    · have hturn₁ := eraNext_lands_in_turnaround hera
      obtain ⟨_, _, hb3⟩ := eraNext_turnaround_bounds hturn hera
      have hcone₁ := turnaround_mass_le_three_d hturn₁
      rcases s₁ with ⟨x₁, d₁⟩
      dsimp [evenMass, evenD] at hb3 hcone₁
      have hd₁_ge : 66 * B + 133 ≤ d₁ := by omega
      unfold eraNext at hera
      rcases hn₀ : evenNext (.D x₀ d₀) with _ | u₁
      · rw [hn₀] at hera; cases hera
      · rw [hn₀] at hera
        dsimp only at hera
        have hc_u₁ : IsCascadeState u₁ = true := by
          rcases u₁ with ⟨y₁, e₁⟩
          dsimp [evenNext, drainBEven] at hn₀
          split_ifs at hn₀ with h1 h2 h3 h4
          · simp only [Option.some.injEq, EvenState.D.injEq] at hn₀
            obtain ⟨rfl, rfl⟩ := hn₀
            dsimp [IsCascadeState]; simp; omega
          · exfalso; dsimp [IsCascadeState] at hturn; simp [h2.1] at hturn; omega
          · obtain ⟨a', d'', hdr, ha_ge⟩ := drainB_eq_some_and_a_ge_sub_of_le
              (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 (by omega)
            rw [hdr] at hn₀
            simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn₀
            have ha'_even := drainB_even (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 a' d'' (by omega) hdr
            have hd_le := drainB_d_le_seven_mul (2 * x₀ - 1) (d₀ + 4 - 2 * x₀) 3 a' d'' hdr
            dsimp [IsCascadeState]
            rcases Nat.mod_two_eq_zero_or_one e₁ with he0 | he1
            · simp [he0]; omega
            · simp [he1]; omega
          · exfalso
            have hd0_ev : d₀ % 2 = 0 := by omega
            dsimp [IsCascadeState] at hturn; simp [hd0_ev] at hturn; omega
          · obtain ⟨a', d'', hdr, ha_ge⟩ := drainB_eq_some_and_a_ge_sub_of_le
              (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 (by omega)
            rw [hdr] at hn₀
            simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn₀
            have ha'_even := drainB_even (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 a' d'' (by omega) hdr
            have hd_le := drainB_d_le_seven_mul (2 * x₀ + 1) (d₀ + 1 - 2 * x₀) 0 a' d'' hdr
            dsimp [IsCascadeState]
            rcases Nat.mod_two_eq_zero_or_one e₁ with he0 | he1
            · simp [he0]; omega
            · simp [he1]; omega
        obtain ⟨v, hr_uv, hc_v, hn_v⟩ := cascadeRun_exists_last_cascade u₁ (.D x₁ d₁) hc_u₁ hera
        rcases v with ⟨xv, dv⟩
        have hdv_bound : d₁ ≤ 7 * dv + 26 := by
          dsimp [IsCascadeState] at hc_v
          dsimp [evenNext, drainBEven] at hn_v
          split_ifs at hn_v with hv1 hv2 hv3 hv4
          · simp [hv1.1, hv1.2] at hc_v
          · rcases hdr : drainB (2 * xv - dv - 5) (dv + 3) 5 with _ | ⟨a', d''⟩
            · rw [hdr] at hn_v; cases hn_v
            · rw [hdr] at hn_v
              simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn_v
              have hd_le := drainB_d_le_seven_mul (dv + 3) (2 * xv - dv - 5) 5 a' d'' hdr
              omega
          · simp [hv3] at hc_v; omega
          · rcases hdr : drainB (2 * xv - dv - 2) (dv + 2) 2 with _ | ⟨a', d''⟩
            · rw [hdr] at hn_v; cases hn_v
            · rw [hdr] at hn_v
              simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn_v
              have hd_le := drainB_d_le_seven_mul (dv + 2) (2 * xv - dv - 2) 2 a' d'' hdr
              omega
          · have hdv0 : dv % 2 = 0 := by omega
            simp [hdv0] at hc_v; omega
        have hdv_ge : 2 * B ≤ dv := by omega
        have hxv_ge : dv + 2 ≤ 2 * xv := by
          dsimp [IsCascadeState] at hc_v
          rcases Nat.mod_two_eq_zero_or_one dv with hdv0 | hdv1
          · simp [hdv0] at hc_v; omega
          · simp [hdv1] at hc_v; omega
        refine ⟨xv, dv, by omega, by omega,
          collatzReachesStar_trans hreach (CollatzReachesStar.head hn₀ hr_uv)⟩

/-! ### Unconditional Impossibility of Two-DFA CTL Certificates (`#623` & `#568`) -/

private def localCtlInv {nL nR : ℕ} [NeZero nL] [NeZero nR]
    (dL : Fin nL → Fin 2 → Fin nL) (hL : dL 0 0 = 0)
    (dR : Fin nR → Fin 2 → Fin nR) (hR : dR 0 0 = 0)
    (acc : List (Fin nL × Fin 6 × Fin 2 × Fin nR))
    (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, c.q = some s ∧
    (CtlCert.readBlank dL hL c.tape.left, s, c.tape.head,
      CtlCert.readBlank dR hR c.tape.right) ∈ acc

private theorem localCtlInv_step {nL nR : ℕ} [NeZero nL] [NeZero nR]
    (M : Machine (Fin 2) (Fin 6))
    (dL : Fin nL → Fin 2 → Fin nL) (hL : dL 0 0 = 0)
    (dR : Fin nR → Fin 2 → Fin nR) (hR : dR 0 0 = 0)
    (acc : List (Fin nL × Fin 6 × Fin 2 × Fin nR))
    (hclos : acc.all (CtlCert.closureOk M dL dR acc) = true)
    (c : Cfg (Fin 2) (Fin 6)) (hc : localCtlInv dL hL dR hR acc c) :
    ∃ c', step M c = some c' ∧ localCtlInv dL hL dR hR acc c' := by
  obtain ⟨s, hq, hmem⟩ := hc
  obtain ⟨q, ⟨a, L, R⟩⟩ := c
  dsimp only at hq hmem
  subst hq
  have hrow := List.all_eq_true.mp hclos _ hmem
  simp only [CtlCert.closureOk] at hrow
  cases hM : M s a with
  | none => rw [hM] at hrow; exact absurd hrow Bool.false_ne_true
  | some r =>
    obtain ⟨s', stmt⟩ := r
    cases s' with
    | none =>
      cases stmt
      rw [hM] at hrow; exact absurd hrow Bool.false_ne_true
    | some s' =>
      cases stmt with
      | write b dir =>
        cases dir with
        | right =>
          rw [hM] at hrow
          refine ⟨⟨some s', ⟨R.head, L.cons b, R.tail⟩⟩, ?_, ?_⟩
          · simp only [step, hM, Option.map_some]; rfl
          · refine ⟨s', rfl, ?_⟩
            have h1 := List.all_eq_true.mp hrow R.head (List.mem_finRange _)
            have h2 := List.all_eq_true.mp h1 (CtlCert.readBlank dR hR R.tail) (List.mem_finRange _)
            have hcondR : dR (CtlCert.readBlank dR hR R.tail) R.head = CtlCert.readBlank dR hR R := by
              rw [← CtlCert.readBlank_cons dR hR, ListBlank.cons_head_tail]
            simp only [hcondR, ↓reduceIte] at h2
            have h3 := of_decide_eq_true h2
            simpa only [CtlCert.readBlank_cons] using h3
        | left =>
          rw [hM] at hrow
          refine ⟨⟨some s', ⟨L.head, L.tail, R.cons b⟩⟩, ?_, ?_⟩
          · simp only [step, hM, Option.map_some]; rfl
          · refine ⟨s', rfl, ?_⟩
            have h1 := List.all_eq_true.mp hrow L.head (List.mem_finRange _)
            have h2 := List.all_eq_true.mp h1 (CtlCert.readBlank dL hL L.tail) (List.mem_finRange _)
            have hcondL : dL (CtlCert.readBlank dL hL L.tail) L.head = CtlCert.readBlank dL hL L := by
              rw [← CtlCert.readBlank_cons dL hL, ListBlank.cons_head_tail]
            simp only [hcondL, ↓reduceIte] at h2
            have h3 := of_decide_eq_true h2
            simpa only [CtlCert.readBlank_cons] using h3

private theorem readBlank_pow_one {nR : ℕ} [NeZero nR]
    (dR : Fin nR → Fin 2 → Fin nR) (hR : dR 0 0 = 0) :
    ∀ d : ℕ, CtlCert.readBlank dR hR ((([1] : List (Fin 2)) ^ d) +> default) =
      (fun q => dR q 1)^[d] 0
  | 0 => rfl
  | d + 1 => by
    change CtlCert.readBlank dR hR ((1 :: (([1] : List (Fin 2)) ^ d)) +> default) =
      (fun q => dR q 1)^[d + 1] 0
    rw [ListBlank.append_cons, CtlCert.readBlank_cons, readBlank_pow_one dR hR d,
      Function.iterate_succ_apply']

private theorem readBlank_pow_pair10_even {nR : ℕ} [NeZero nR]
    (dR : Fin nR → Fin 2 → Fin nR) (hR : dR 0 0 = 0) (tail : ListBlank (Fin 2)) :
    ∀ x : ℕ, CtlCert.readBlank dR hR ((([1, 0] : List (Fin 2)) ^ (2 * x)) +> tail) =
      (fun q => dR (dR (dR (dR q 0) 1) 0) 1)^[x] (CtlCert.readBlank dR hR tail)
  | 0 => rfl
  | x + 1 => by
    have hmul : 2 * (x + 1) = (2 * x + 1) + 1 := by omega
    rw [hmul]
    change CtlCert.readBlank dR hR
      ((1 :: 0 :: 1 :: 0 :: (([1, 0] : List (Fin 2)) ^ (2 * x))) +> tail) = _
    simp only [ListBlank.append_cons, CtlCert.readBlank_cons]
    rw [readBlank_pow_pair10_even dR hR tail x, Function.iterate_succ_apply']

private theorem evenEncode_abstraction {nL nR : ℕ} [NeZero nL] [NeZero nR]
    (dL : Fin nL → Fin 2 → Fin nL) (hL : dL 0 0 = 0)
    (dR : Fin nR → Fin 2 → Fin nR) (hR : dR 0 0 = 0) (x d : ℕ) :
    (evenEncode (.D x d)).q = some D ∧
    (evenEncode (.D x d)).tape.head = 1 ∧
    CtlCert.readBlank dL hL (evenEncode (.D x d)).tape.left = 0 ∧
    CtlCert.readBlank dR hR (evenEncode (.D x d)).tape.right =
      dR ((fun q => dR (dR (dR (dR q 0) 1) 0) 1)^[x]
        (dR ((fun q => dR q 1)^[d] 0) 0)) 0 := by
  have henc : evenEncode (.D x d) = D_cfg (2 * x + 1) 0 1 d := rfl
  rw [henc]
  unfold D_cfg Cfg.headRight
  set tail0 := (([0] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ d) +> default)
  have hR_eq : (([1, 0] : List (Fin 2)) ^ (2 * x + 1)) +>
      ((([1, 1, 0] : List (Fin 2)) ^ 0) +> tail0) =
      ListBlank.cons 1 (ListBlank.cons 0 ((([1, 0] : List (Fin 2)) ^ (2 * x)) +> tail0)) := by
    change (1 :: 0 :: (([1, 0] : List (Fin 2)) ^ (2 * x))) +> tail0 = _
    simp only [ListBlank.append_cons]
  rw [hR_eq]
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  refine ⟨trivial, trivial, rfl, ?_⟩
  rw [CtlCert.readBlank_cons, readBlank_pow_pair10_even dR hR tail0 x]
  have htail0 : CtlCert.readBlank dR hR tail0 = dR ((fun q => dR q 1)^[d] 0) 0 := by
    dsimp [tail0]
    change CtlCert.readBlank dR hR ((0 :: []) +> ((([1] : List (Fin 2)) ^ d) +> default)) = _
    rw [ListBlank.append_cons, CtlCert.readBlank_cons]
    change dR (CtlCert.readBlank dR hR ((([1] : List (Fin 2)) ^ d) +> default)) 0 = _
    rw [readBlank_pow_one dR hR d]
  rw [htail0]

private theorem gaMultiStep_append {M : Machine (Fin 2) (Fin 6)} {m n : ℕ}
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : multiStep M c₁ m = some c₂) (h2 : multiStep M c₂ n = some c₃) :
    multiStep M c₁ (m + n) = some c₃ := by
  unfold multiStep at h1 h2 ⊢
  rw [Nat.add_comm m n, Function.iterate_add_apply, h1]
  exact h2

private theorem reachesStar_of_collatzReachesStar (M : Machine (Fin 2) (Fin 6))
    (hva : IsValidAcceleration M evenStart evenEncode evenNext) :
    ∀ {s₁ s₂ : EvenState}, CollatzReachesStar evenNext s₁ s₂ →
      ReachesStar M (evenEncode s₁) (evenEncode s₂) := by
  intro s₁ s₂ ⟨n, hn⟩
  induction n generalizing s₁ with
  | zero =>
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at hn
    subst hn
    exact ⟨0, rfl⟩
  | succ n ih =>
    unfold CollatzReachesIn at hn
    rw [Function.iterate_succ_apply, Option.bind_some] at hn
    rcases hs : evenNext s₁ with _ | smid
    · rw [hs] at hn
      have hnone : ∀ k, (fun x => Option.bind x evenNext)^[k] none = none := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
      rw [hnone] at hn; simp at hn
    · rw [hs] at hn
      have h1 := hva.step_some s₁ smid hs
      obtain ⟨k1, _, hk1⟩ := h1
      obtain ⟨k2, hk2⟩ := ih hn
      exact ⟨k1 + k2, gaMultiStep_append hk1 hk2⟩

/-- Master impossibility theorem for any binary 6-state machine accelerated by
`(evenStart, evenEncode, evenNext)`. -/
theorem ctlCheck_eq_false_of_even_acceleration
    (M : Machine (Fin 2) (Fin 6))
    (hva : IsValidAcceleration M evenStart evenEncode evenNext)
    (nL nR : ℕ) [NeZero nL] [NeZero nR]
    (dL : Fin nL → Fin 2 → Fin nL)
    (dR : Fin nR → Fin 2 → Fin nR)
    (acc : List (Fin nL × Fin 6 × Fin 2 × Fin nR)) :
    CtlCert.ctlCheck M dL dR acc = false := by
  rcases hchk : CtlCert.ctlCheck M dL dR acc with _ | _
  · rfl
  · exfalso
    have hnotHalt : IsDoesNotHalt M :=
      CtlCert.ctl_certificate_implies_is_does_not_halt M dL dR acc hchk
    have hva_era : IsValidAcceleration M evenStart evenEncode eraNext := by
      refine hva.of_collatz (embed := id) (CollatzReachesStar.refl evenNext evenStart) ?_
      intro s
      unfold eraNext
      rcases hn : evenNext s with _ | s₁
      · simp only [Option.map_none]; exact CollatzStepsTo.of_eq hn
      · simp only
        have hspec := cascadeRun_spec s₁
        rcases hcr : cascadeRun s₁ with _ | s_end
        · rw [hcr] at hspec; simp only [Option.map_none]; exact CollatzStepsTo.head hn hspec
        · rw [hcr] at hspec; simp only [Option.map_some, id_eq]; exact CollatzReachesPlus.head hn hspec.1
    have hnh_era : ¬ CollatzHalts eraNext evenStart :=
      (IsValidAcceleration.isDoesNotHalt_iff hva_era).mp hnotHalt
    have hchk' := hchk
    simp only [CtlCert.ctlCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk'
    obtain ⟨⟨⟨hL, hR⟩, hinit⟩, hclos⟩ := hchk'
    have hinv_init : localCtlInv dL hL dR hR acc (init []) := ⟨default, rfl, hinit⟩
    have hinv_reach : ∀ {c}, ReachesStar M (init []) c → localCtlInv dL hL dR hR acc c := by
      intro c ⟨n, hn⟩
      exact CtlCert.ctl_multiStep_inv M (localCtlInv dL hL dR hR acc)
        (localCtlInv_step M dL hL dR hR acc hclos) (init []) hinv_init n c hn
    obtain ⟨xt, dt, hxt_ge, hdt_ge, hreach_even⟩ := orbit_reaches_large_both_of_nonhalt hnh_era nR
    have hreach_cfg : ReachesStar M (init []) (evenEncode (.D xt dt)) := by
      obtain ⟨k0, hk0⟩ := hva.init_reaches
      obtain ⟨k1, hk1⟩ := reachesStar_of_collatzReachesStar M hva hreach_even
      exact ⟨k0 + k1, gaMultiStep_append hk0 hk1⟩
    have hinv_t := hinv_reach hreach_cfg
    let stepD : Fin nR → Fin nR := fun q => dR q 1
    let stepX : Fin nR → Fin nR := fun q => dR (dR (dR (dR q 0) 1) 0) 1
    obtain ⟨Pd, hPd1, hPd_per⟩ := fin_iterate_periodic stepD 0
    let qd := dR (stepD^[dt] 0) 0
    obtain ⟨Px, hPx1, hPx_per⟩ := fin_iterate_periodic stepX qd
    have hMod1 : 1 ≤ Px * Pd := Nat.mul_pos hPx1 hPd1
    obtain ⟨xh, dh, hxh_ge, hdh_ge, hxh_mod, hdh_mod, hhalt1⟩ :=
      halt1_dense_mod2D hMod1 xt dt nR
    have hxh_Px : xh % Px = xt % Px := by
      have h1 := Nat.mod_mod_of_dvd xh (Nat.dvd_mul_right Px Pd)
      have h2 := Nat.mod_mod_of_dvd xt (Nat.dvd_mul_right Px Pd)
      rw [← h1, ← h2, hxh_mod]
    have hdh_Pd : dh % Pd = dt % Pd := by
      have h1 := Nat.mod_mod_of_dvd dh (Nat.dvd_mul_left Pd Px)
      have h2 := Nat.mod_mod_of_dvd dt (Nat.dvd_mul_left Pd Px)
      rw [← h1, ← h2, hdh_mod]
    have hd_st : stepD^[dh] 0 = stepD^[dt] 0 := hPd_per dh dt hdh_ge hdt_ge hdh_Pd
    have hx_st : stepX^[xh] (dR (stepD^[dh] 0) 0) = stepX^[xt] qd := by
      rw [hd_st]
      exact hPx_per xh xt hxh_ge hxt_ge hxh_Px
    obtain ⟨hq_t, hhd_t, hL_t, hR_t⟩ := evenEncode_abstraction dL hL dR hR xt dt
    obtain ⟨hq_h, hhd_h, hL_h, hR_h⟩ := evenEncode_abstraction dL hL dR hR xh dh
    have hinv_h : localCtlInv dL hL dR hR acc (evenEncode (.D xh dh)) := by
      obtain ⟨s, hs, hmem⟩ := hinv_t
      rw [hq_t] at hs; injection hs with hs'; subst hs'
      rw [hhd_t, hL_t, hR_t] at hmem
      refine ⟨D, hq_h, ?_⟩
      rw [hhd_h, hL_h, hR_h, hx_st]
      exact hmem
    obtain ⟨cfg_end, ⟨kh, hkh⟩, hnone⟩ := hva.step_none (.D xh dh) hhalt1
    have hinv_end : localCtlInv dL hL dR hR acc cfg_end :=
      CtlCert.ctl_multiStep_inv M (localCtlInv dL hL dR hR acc)
        (localCtlInv_step M dL hL dR hR acc hclos) (evenEncode (.D xh dh)) hinv_h kh cfg_end hkh
    obtain ⟨c_next, hstep_some, _⟩ := localCtlInv_step M dL hL dR hR acc hclos cfg_end hinv_end
    rw [hstep_some] at hnone
    cases hnone

/-- **Theorem (`THM-NO-TWO-DFA-CTL-623`)**:
No Two-DFA closed tape language certificate (`BusyBeaver.CtlCert.ctlCheck`) of *any* finite size
`(nL, nR) ∈ ℕ²` exists for BB(6) Holdout #623 (`target`). -/
theorem ctlCheck_target_eq_false
    (nL nR : ℕ) [NeZero nL] [NeZero nR]
    (dL : Fin nL → Fin 2 → Fin nL)
    (dR : Fin nR → Fin 2 → Fin nR)
    (acc : List (Fin nL × Fin 6 × Fin 2 × Fin nR)) :
    CtlCert.ctlCheck target dL dR acc = false :=
  ctlCheck_eq_false_of_even_acceleration target is_valid_even_acceleration nL nR dL dR acc

/-- **Theorem (`THM-NO-TWO-DFA-CTL-568`)**:
No Two-DFA closed tape language certificate (`BusyBeaver.CtlCert.ctlCheck`) of *any* finite size
`(nL, nR) ∈ ℕ²` exists for Sibling BB(6) Holdout #568 (`target568`). -/
theorem ctlCheck_target568_eq_false
    (nL nR : ℕ) [NeZero nL] [NeZero nR]
    (dL : Fin nL → Fin 2 → Fin nL)
    (dR : Fin nR → Fin 2 → Fin nR)
    (acc : List (Fin nL × Fin 6 × Fin 2 × Fin nR)) :
    CtlCert.ctlCheck target568 dL dR acc = false :=
  ctlCheck_eq_false_of_even_acceleration target568 is_valid_even_acceleration_568 nL nR dL dR acc

end Holdout623


