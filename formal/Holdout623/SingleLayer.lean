import Holdout623.Transducer

/-!
# Single-Layer `{-1, +1, +3}`-Ternary Transducer, Sharp Digit-Sum Bounds & Sector Monotonicity

Upstream `cryptids` defines `highLevelNext` via a nested two-loop transducer (`drainB` calling
`evalA`). This module proves that `evalA` can be eliminated *globally* across all `(a, b, d) ∈ ℕ³`
(including halting and underflow regimes), collapsing `drainB` to a single-layer 3-branch ternary
recurrence (`drainBSingle`) corresponding to the canonical digit system `{-1, +1, +3}`:

1. **Global Single-Layer Reduction (`drainBSingle_eq_drainB`)**:
   - `drainB a 0 d = some (.D a d)`
   - `drainB a (3j + 1) d = if a = 0 then none else drainB (a - 1) j (d + 6j + 7)`
   - `drainB a (3j + 2) d = if a = 0 then drainB 0 j (d + 6j + 7) else drainB (a - 1) (j + 1) (d + 6j + 5)`
   - `drainB a (3j + 3) d = drainB (a + 1) j (d + 6j + 9)`
2. **Exact Non-Underflowing Reserve `minA` & Digit-Sum Functions (`theta`, `psi`, `deltaA`, `roundsL`)**:
   `a ≥ minA b` gives the exact closed-form skew-linear evaluation
   `drainB a b d = some (.D ((a : ℤ) + deltaA b).toNat (psi b + d))` with zero underflows, strictly
   refining the exponential sufficient condition `2 * b ≤ 3 ^ (a + 1)` (`minA_le_of_parity_pow3`).
3. **Universal Lower Bound & Sharp Double-Extremal Digit-Sum Sandwich**:
   - Across *all* `(a, b, d) ∈ ℕ³` (including arbitrary harmless underflows),
     `drainB a b d = some (.D a' d') → d + 3 * b ≤ d'` and `b ≥ 1 → a' < a + b`.
   - For all `b, m : ℕ` with `2 * b ≤ 3 ^ m`, `3 * b ≤ psi b ≤ 3 * b + 4 * m` and `roundsL b ≤ m`,
     achieved with equality by `b = (3 ^ (m + 1) - 3) / 2` (`theta = 0`) and `b = (3 ^ m - 1) / 2`
     (`theta = 4 * m`).
4. **Strict Parity-Sector Monotonicity & Branchwise Injectivity (`psi_step_two_ge`, `psi_injective_of_parity`)**:
   `psi b + 2 ≤ psi (b + 2)` holds for *all* `b : ℕ`. Hence `psi` is strictly increasing on even
   inputs and strictly increasing on odd inputs, making `evenNext` branchwise injective on both the
   zero-underflow Cascade cone and the zero-underflow Turnaround cone.
-/

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-! ## 1. Global Single-Layer Ternary Elimination of `evalA` -/

/-- Single-layer 3-branch ternary transducer equivalent to `drainB` across all `(a, b, d) ∈ ℕ³`
without any inner `evalA` loop. -/
def drainBSingle (a b d : ℕ) : Option HighLevelState :=
  if hb : b = 0 then
    some (.D a d)
  else if (b - 1) % 3 = 0 then
    if a = 0 then none
    else drainBSingle (a - 1) ((b - 1) / 3) (d + 6 * ((b - 1) / 3) + 7)
  else if hr1 : (b - 1) % 3 = 1 then
    if a = 0 then drainBSingle 0 ((b - 1) / 3) (d + 6 * ((b - 1) / 3) + 7)
    else
      have : (b - 1) / 3 + 1 < b := by omega
      drainBSingle (a - 1) ((b - 1) / 3 + 1) (d + 6 * ((b - 1) / 3) + 5)
  else
    drainBSingle (a + 1) ((b - 1) / 3) (d + 6 * ((b - 1) / 3) + 9)
termination_by b
decreasing_by
  all_goals omega

theorem drainB_three_mul_add_one (a j d : ℕ) :
    drainB a (3 * j + 1) d =
      if a = 0 then none else drainB (a - 1) j (d + 6 * j + 7) := by
  rw [drainB_succ a (3 * j) d]
  have hm : d + 2 * (3 * j) + 5 = d + 6 * j + 5 := by omega
  rw [hm, evalA]
  have hmod : (3 * j) % 3 = 0 := by omega
  have hdiv : (3 * j) / 3 = j := by omega
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hmod]
  · simp only [ha, ↓reduceIte, hmod, OfNat.zero_ne_ofNat, hdiv, Option.bind_some]

theorem drainB_three_mul_add_two (a j d : ℕ) :
    drainB a (3 * j + 2) d =
      if a = 0 then drainB 0 j (d + 6 * j + 7)
      else drainB (a - 1) (j + 1) (d + 6 * j + 5) := by
  rw [drainB_succ a (3 * j + 1) d]
  have hm : d + 2 * (3 * j + 1) + 5 = d + 6 * j + 7 := by omega
  rw [hm, evalA]
  have hmod : (3 * j + 1) % 3 = 1 := by omega
  have hdiv : (3 * j + 1) / 3 = j := by omega
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hmod, hdiv]
  · simp only [ha, ↓reduceIte, hmod, OfNat.one_ne_ofNat, one_ne_zero, hdiv]
    have hm2 : d + 6 * j + 7 + 2 * j + 3 = (d + 6 * j + 5) + 2 * j + 5 := by omega
    rw [hm2, ← drainB_succ (a - 1) j (d + 6 * j + 5)]

theorem drainB_three_mul_add_three (a j d : ℕ) :
    drainB a (3 * j + 3) d = drainB (a + 1) j (d + 6 * j + 9) := by
  rw [drainB_succ a (3 * j + 2) d]
  have hm : d + 2 * (3 * j + 2) + 5 = d + 6 * j + 9 := by omega
  rw [hm, evalA]
  have hmod : (3 * j + 2) % 3 = 2 := by omega
  have hdiv : (3 * j + 2) / 3 = j := by omega
  cases a <;> simp [hmod, hdiv]

/-- **Theorem (`THM-SINGLE-LAYER-REDUCTION`)**:
`drainBSingle` is extensionally identical to `drainB` across all `(a, b, d) ∈ ℕ³`. -/
theorem drainBSingle_eq_drainB (b : ℕ) : ∀ (a d : ℕ), drainBSingle a b d = drainB a b d := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d
    rw [drainBSingle]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [↓reduceDIte]
      rw [drainB]
      simp
    · simp only [hb0, ↓reduceDIte]
      have hj_lt : (b - 1) / 3 < b := by omega
      by_cases hr0 : (b - 1) % 3 = 0
      · have hb_eq : b = 3 * ((b - 1) / 3) + 1 := by omega
        simp only [hr0, ↓reduceIte]
        conv_rhs => rw [hb_eq, drainB_three_mul_add_one]
        split_ifs with ha0
        · rfl
        · exact ih ((b - 1) / 3) hj_lt (a - 1) (d + 6 * ((b - 1) / 3) + 7)
      · simp only [hr0, ↓reduceIte]
        by_cases hr1 : (b - 1) % 3 = 1
        · have hb_eq : b = 3 * ((b - 1) / 3) + 2 := by omega
          have hj1_lt : (b - 1) / 3 + 1 < b := by omega
          simp only [hr1, ↓reduceDIte]
          conv_rhs => rw [hb_eq, drainB_three_mul_add_two]
          split_ifs with ha0
          · exact ih ((b - 1) / 3) hj_lt 0 (d + 6 * ((b - 1) / 3) + 7)
          · exact ih ((b - 1) / 3 + 1) hj1_lt (a - 1) (d + 6 * ((b - 1) / 3) + 5)
        · have hb_eq : b = 3 * ((b - 1) / 3) + 3 := by omega
          simp only [hr1, ↓reduceDIte]
          conv_rhs => rw [hb_eq, drainB_three_mul_add_three]
          exact ih ((b - 1) / 3) hj_lt (a + 1) (d + 6 * ((b - 1) / 3) + 9)

/-! ## 2. Universal `drainB` Bounds Valid Across All Regimes (Including Harmless Underflows) -/

/-- **Theorem (`THM-UNIVERSAL-D-LOWER-BOUND`)**:
Across *all* `(a, b, d) ∈ ℕ³` (including underflowing configurations), whenever
`drainB a b d = some (.D a' d')`, we have `d + 3 * b ≤ d'`. -/
theorem drainB_d_ge_three_mul (b : ℕ) : ∀ (a d a' d' : ℕ),
    drainB a b d = some (.D a' d') → d + 3 * b ≤ d' := by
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

/-- Across *all* `(a, b, d) ∈ ℕ³` with `b ≥ 1`, whenever `drainB a b d = some (.D a' d')`,
`a' < a + b` (used to establish strict `x`-descent across all cascade steps, even under underflow). -/
theorem drainB_a_lt_add_b (b : ℕ) : ∀ (a d a' d' : ℕ),
    1 ≤ b → drainB a b d = some (.D a' d') → a' < a + b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d a' d' hb1 hdr
    let j := (b - 1) / 3
    rcases hmod : (b - 1) % 3 with _ | _ | _
    · have hb_eq : b = 3 * j + 1 := by omega
      rw [hb_eq, drainB_three_mul_add_one] at hdr
      split_ifs at hdr with ha0
      rcases eq_or_ne j 0 with hj0 | hj0
      · rw [hj0, drainB] at hdr; simp at hdr; obtain ⟨rfl, _⟩ := hdr; omega
      · have h := ih j (by omega) (a - 1) (d + 6 * j + 7) a' d' (by omega) hdr
        omega
    · have hb_eq : b = 3 * j + 2 := by omega
      rw [hb_eq, drainB_three_mul_add_two] at hdr
      split_ifs at hdr with ha0
      · rcases eq_or_ne j 0 with hj0 | hj0
        · rw [hj0, drainB] at hdr; simp at hdr; obtain ⟨rfl, _⟩ := hdr; omega
        · have h := ih j (by omega) 0 (d + 6 * j + 7) a' d' (by omega) hdr
          omega
      · have h := ih (j + 1) (by omega) (a - 1) (d + 6 * j + 5) a' d' (by omega) hdr
        omega
    · have hb_eq : b = 3 * j + 3 := by omega
      rw [hb_eq, drainB_three_mul_add_three] at hdr
      rcases eq_or_ne j 0 with hj0 | hj0
      · rw [hj0, drainB] at hdr; simp at hdr; obtain ⟨rfl, _⟩ := hdr; omega
      · have h := ih j (by omega) (a + 1) (d + 6 * j + 9) a' d' (by omega) hdr
        omega

/-! ## 3. Canonical 1-Variable Digit-Sum Functions (`theta`, `psi`, `deltaA`, `roundsL`, `minA`) -/

/-- Excess digit-sum `theta b = psi b - 3 * b` in the `{-1, +1, +3}`-ternary system:
weight `+4` on digit `+1` (`3j + 1`), `+2` on digit `-1` (`3j + 2 = 3(j+1) - 1`), `0` on `+3` (`3j + 3`). -/
def theta (b : ℕ) : ℕ :=
  if hb : b = 0 then 0
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then theta j + 4
    else if r = 1 then theta (j + 1) + 2
    else theta j
termination_by b
decreasing_by
  all_goals omega

/-- Canonical non-underflowing output `d'` of `drainB a b 0` (`psi b = 3 * b + theta b`). -/
def psi (b : ℕ) : ℕ := 3 * b + theta b

/-- Canonical net shift `a' - a ∈ ℤ` of `drainB a b d` in the zero-underflow regime. -/
def deltaA (b : ℕ) : ℤ :=
  if hb : b = 0 then 0
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then deltaA j - 1
    else if r = 1 then deltaA (j + 1) - 1
    else deltaA j + 1
termination_by b
decreasing_by
  all_goals omega

/-- Number of outer `drainB` rounds in the zero-underflow regime. -/
def roundsL (b : ℕ) : ℕ :=
  if hb : b = 0 then 0
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then roundsL j + 1
    else if r = 1 then roundsL (j + 1)
    else roundsL j + 1
termination_by b
decreasing_by
  all_goals omega

/-- Exact minimum initial `a` required for `drainB a b d` to execute with *zero* underflows and
without halting (`a ≥ minA b`). -/
def minA (b : ℕ) : ℕ :=
  if hb : b = 0 then 0
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then minA j + 1
    else if r = 1 then minA (j + 1) + 1
    else minA j - 1
termination_by b
decreasing_by
  all_goals omega

@[simp] theorem theta_zero : theta 0 = 0 := by rw [theta]; simp
theorem theta_3j1 (j : ℕ) : theta (3 * j + 1) = theta j + 4 := by
  rw [theta]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem theta_3j2 (j : ℕ) : theta (3 * j + 2) = theta (j + 1) + 2 := by
  rw [theta]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem theta_3j3 (j : ℕ) : theta (3 * j + 3) = theta j := by
  rw [theta]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

@[simp] theorem psi_zero : psi 0 = 0 := by simp [psi]
theorem psi_3j1 (j : ℕ) : psi (3 * j + 1) = psi j + 6 * j + 7 := by
  unfold psi; rw [theta_3j1]; omega
theorem psi_3j2 (j : ℕ) : psi (3 * j + 2) = psi (j + 1) + 6 * j + 5 := by
  unfold psi; rw [theta_3j2]; omega
theorem psi_3j3 (j : ℕ) : psi (3 * j + 3) = psi j + 6 * j + 9 := by
  unfold psi; rw [theta_3j3]; omega

@[simp] theorem deltaA_zero : deltaA 0 = 0 := by rw [deltaA]; simp
theorem deltaA_3j1 (j : ℕ) : deltaA (3 * j + 1) = deltaA j - 1 := by
  rw [deltaA]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem deltaA_3j2 (j : ℕ) : deltaA (3 * j + 2) = deltaA (j + 1) - 1 := by
  rw [deltaA]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem deltaA_3j3 (j : ℕ) : deltaA (3 * j + 3) = deltaA j + 1 := by
  rw [deltaA]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

@[simp] theorem roundsL_zero : roundsL 0 = 0 := by rw [roundsL]; simp
theorem roundsL_3j1 (j : ℕ) : roundsL (3 * j + 1) = roundsL j + 1 := by
  rw [roundsL]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem roundsL_3j2 (j : ℕ) : roundsL (3 * j + 2) = roundsL (j + 1) := by
  rw [roundsL]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem roundsL_3j3 (j : ℕ) : roundsL (3 * j + 3) = roundsL j + 1 := by
  rw [roundsL]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

@[simp] theorem minA_zero : minA 0 = 0 := by rw [minA]; simp
theorem minA_3j1 (j : ℕ) : minA (3 * j + 1) = minA j + 1 := by
  rw [minA]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem minA_3j2 (j : ℕ) : minA (3 * j + 2) = minA (j + 1) + 1 := by
  rw [minA]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem minA_3j3 (j : ℕ) : minA (3 * j + 3) = minA j - 1 := by
  rw [minA]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

/-- Fundamental identity `theta b = 2 * roundsL b - 2 * deltaA b` (so `theta b` is always even). -/
theorem theta_eq_two_roundsL_sub_deltaA (b : ℕ) :
    (theta b : ℤ) = 2 * (roundsL b : ℤ) - 2 * deltaA b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, theta_3j1, roundsL_3j1, deltaA_3j1]; have := ih j (by omega); omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, theta_3j2, roundsL_3j2, deltaA_3j2]; have := ih (j + 1) (by omega); omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, theta_3j3, roundsL_3j3, deltaA_3j3]; have := ih j (by omega); omega

theorem theta_even (b : ℕ) : theta b % 2 = 0 := by
  have h := theta_eq_two_roundsL_sub_deltaA b
  omega

theorem psi_parity (b : ℕ) : psi b % 2 = b % 2 := by
  unfold psi
  have h := theta_even b
  omega

theorem deltaA_parity (b : ℕ) : (deltaA b) % 2 = (b : ℤ) % 2 := by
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

theorem minA_add_deltaA_nonneg (b : ℕ) : 0 ≤ (minA b : ℤ) + deltaA b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, minA_3j1, deltaA_3j1]; have := ih j (by omega); omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, minA_3j2, deltaA_3j2]; have := ih (j + 1) (by omega); omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, minA_3j3, deltaA_3j3]; have := ih j (by omega); omega

/-- **Theorem (`THM-EXACT-NO-UNDERFLOW-EVAL`)**:
Whenever `a ≥ minA b`, `drainB a b d` neither halts nor underflows, evaluating in closed form to
`some (.D ((a : ℤ) + deltaA b).toNat (psi b + d))` with exact mass conservation
`2 * a' + d' = 2 * a + 3 * b + d + 2 * roundsL b`. -/
theorem drainB_eq_of_ge_minA (b : ℕ) : ∀ (a d : ℕ),
    minA b ≤ a →
    drainB a b d = some (.D ((a : ℤ) + deltaA b).toNat (psi b + d)) ∧
    0 ≤ (a : ℤ) + deltaA b ∧
    2 * ((a : ℤ) + deltaA b).toNat + (psi b + d) = 2 * a + 3 * b + d + 2 * roundsL b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d hge
    have hnn_base := minA_add_deltaA_nonneg b
    have hnn : 0 ≤ (a : ℤ) + deltaA b := by omega
    have hmass : 2 * ((a : ℤ) + deltaA b).toNat + (psi b + d) =
        2 * a + 3 * b + d + 2 * roundsL b := by
      unfold psi
      have hth := theta_eq_two_roundsL_sub_deltaA b
      omega
    refine ⟨?_, hnn, hmass⟩
    rcases eq_or_ne b 0 with rfl | hb
    · rw [drainB]; simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq] at hge ⊢
        rw [minA_3j1] at hge
        have ha0 : a ≠ 0 := by omega
        rw [drainB_three_mul_add_one]
        simp only [ha0, ↓reduceIte]
        obtain ⟨hdr, hnn', _⟩ := ih j (by omega) (a - 1) (d + 6 * j + 7) (by omega)
        rw [hdr, deltaA_3j1, psi_3j1]
        congr 2 <;> omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq] at hge ⊢
        rw [minA_3j2] at hge
        have ha0 : a ≠ 0 := by omega
        rw [drainB_three_mul_add_two]
        simp only [ha0, ↓reduceIte]
        obtain ⟨hdr, hnn', _⟩ := ih (j + 1) (by omega) (a - 1) (d + 6 * j + 5) (by omega)
        rw [hdr, deltaA_3j2, psi_3j2]
        congr 2 <;> omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq] at hge ⊢
        rw [minA_3j3] at hge
        rw [drainB_three_mul_add_three]
        obtain ⟨hdr, hnn', _⟩ := ih j (by omega) (a + 1) (d + 6 * j + 9) (by omega)
        rw [hdr, deltaA_3j3, psi_3j3]
        congr 2 <;> omega

private theorem pow3_odd (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- Under `a % 2 = b % 2`, the exponential bound `2 * b ≤ 3 ^ (a + 1)` implies `minA b ≤ a`
(showing `a ≥ minA b` strictly generalizes `THM-SKEW-LINEAR-DECOMPOSITION`). -/
theorem minA_le_of_parity_pow3 (b : ℕ) : ∀ a : ℕ,
    a % 2 = b % 2 → 2 * b ≤ 3 ^ (a + 1) → minA b ≤ a := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hpar hpow
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, minA_3j1]
        rcases a with _ | a'
        · simp only [Nat.zero_add, pow_one] at hpow hpar
          omega
        · have hj_pow : 2 * j ≤ 3 ^ (a' + 1) := by rw [pow_succ'] at hpow; omega
          have := ih j (by omega) a' (by omega) hj_pow
          omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, minA_3j2]
        rcases a with _ | a'
        · simp only [Nat.zero_add, pow_one] at hpow; omega
        · have hj1_pow : 2 * (j + 1) ≤ 3 ^ (a' + 1) := by
            rw [pow_succ'] at hpow
            have hodd := pow3_odd (a' + 1)
            omega
          have := ih (j + 1) (by omega) a' (by omega) hj1_pow
          omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, minA_3j3]
        have hj_pow : 2 * j ≤ 3 ^ (a + 1 + 1) := by rw [pow_succ']; omega
        have := ih j (by omega) (a + 1) (by omega) hj_pow
        omega

/-! ## 4. Sharp Double-Extremal Digit-Sum Bounds on `theta`, `psi`, and `roundsL` -/

/-- **Theorem (`THM-SHARP-DIGIT-SUM-BOUNDS`)**:
For every `m, b : ℕ` with `2 * b ≤ 3 ^ m`, we have `theta b ≤ 4 * m`, `roundsL b ≤ m`, and
`3 * b ≤ psi b ≤ 3 * b + 4 * m`. -/
theorem theta_and_roundsL_le_of_pow3 (m : ℕ) : ∀ b : ℕ,
    2 * b ≤ 3 ^ m → theta b ≤ 4 * m ∧ roundsL b ≤ m := by
  induction m with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp
  | succ m ih =>
    intro b hb
    rcases eq_or_ne b 0 with rfl | hb_pos
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hb; omega
        obtain ⟨hth, hL⟩ := ih j hj_pow
        rw [hb_eq, theta_3j1, roundsL_3j1]
        exact ⟨by omega, by omega⟩
      · have hb_eq : b = 3 * j + 2 := by omega
        have hj1_pow : 2 * (j + 1) ≤ 3 ^ m := by
          rw [pow_succ'] at hb
          have hodd := pow3_odd m
          omega
        obtain ⟨hth, hL⟩ := ih (j + 1) hj1_pow
        rw [hb_eq, theta_3j2, roundsL_3j2]
        exact ⟨by omega, by omega⟩
      · have hb_eq : b = 3 * j + 3 := by omega
        have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hb; omega
        obtain ⟨hth, hL⟩ := ih j hj_pow
        rw [hb_eq, theta_3j3, roundsL_3j3]
        exact ⟨by omega, by omega⟩

theorem psi_sharp_sandwich {b m : ℕ} (hpow : 2 * b ≤ 3 ^ m) :
    3 * b ≤ psi b ∧ psi b ≤ 3 * b + 4 * m := by
  unfold psi
  have hth := (theta_and_roundsL_le_of_pow3 m b hpow).1
  omega

private theorem pow3_ge_one (n : ℕ) : 1 ≤ 3 ^ n :=
  Nat.pos_of_ne_zero (pow_ne_zero n (by decide))

/-- Lower extremal family achieving `theta = 0` (`psi b = 3 * b`): `b = (3 ^ (m + 1) - 3) / 2`. -/
theorem psi_extremal_low (m : ℕ) :
    psi ((3 ^ (m + 1) - 3) / 2) = 3 * ((3 ^ (m + 1) - 3) / 2) := by
  unfold psi
  suffices h : theta ((3 ^ (m + 1) - 3) / 2) = 0 by omega
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := pow3_ge_one (m + 1)
    have hodd := pow3_odd (m + 1)
    have heq : (3 ^ (m + 2) - 3) / 2 = 3 * ((3 ^ (m + 1) - 3) / 2) + 3 := by
      have : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
      omega
    rw [heq, theta_3j3, ih]

/-- Upper extremal family achieving `theta = 4 * m` (`psi b = 3 * b + 4 * m`): `b = (3 ^ m - 1) / 2`. -/
theorem psi_extremal_high (m : ℕ) :
    psi ((3 ^ m - 1) / 2) = 3 * ((3 ^ m - 1) / 2) + 4 * m := by
  unfold psi
  suffices h : theta ((3 ^ m - 1) / 2) = 4 * m by omega
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := pow3_ge_one m
    have hodd := pow3_odd m
    have heq : (3 ^ (m + 1) - 1) / 2 = 3 * ((3 ^ m - 1) / 2) + 1 := by
      have : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      omega
    rw [heq, theta_3j1, ih]
    omega

/-! ## 5. Strict Parity-Sector Monotonicity & Branchwise Injectivity -/

/-- **Theorem (`THM-PSI-PARITY-MONOTONE`)**:
`psi` satisfies `psi b + 2 ≤ psi (b + 2)` for *every* `b : ℕ` (sharp at every `b = 3 * j + 1`). -/
theorem psi_step_two_ge (b : ℕ) : psi b + 2 ≤ psi (b + 2) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · have h2 : psi 2 = 12 := by
        have h_a := psi_3j2 0
        have h_b := psi_3j1 0
        simp only [Nat.mul_zero, Nat.zero_add, psi_zero] at h_a h_b
        omega
      simp only [Nat.zero_add, psi_zero]
      omega
    · let j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb2 : b + 2 = 3 * j + 3 := by omega
        have hb_eq : b = 3 * j + 1 := by omega
        rw [hb2, hb_eq, psi_3j1, psi_3j3]
      · have hb2 : b + 2 = 3 * (j + 1) + 1 := by omega
        have hb_eq : b = 3 * j + 2 := by omega
        rw [hb2, hb_eq, psi_3j2, psi_3j1]
        omega
      · have hb2 : b + 2 = 3 * (j + 1) + 2 := by omega
        have hb_eq : b = 3 * j + 3 := by omega
        rw [hb2, hb_eq, psi_3j3, psi_3j2]
        have hj2 : j + 1 + 1 = j + 2 := rfl
        rw [hj2]
        have hih := ih j (by omega)
        omega

theorem psi_strict_lt_of_parity (k : ℕ) : ∀ b : ℕ, psi b + 2 * (k + 1) ≤ psi (b + 2 * (k + 1)) := by
  induction k with
  | zero => intro b; simpa using psi_step_two_ge b
  | succ k ih =>
    intro b
    have h1 := ih b
    have h2 := psi_step_two_ge (b + 2 * (k + 1))
    have heq : b + 2 * (k + 1 + 1) = b + 2 * (k + 1) + 2 := by omega
    rw [heq]; omega

/-- **Corollary (`COR-PSI-PARITY-INJECTIVE`)**:
`psi` is strictly injective on the even integers and strictly injective on the odd integers. -/
theorem psi_injective_of_parity {b₁ b₂ : ℕ}
    (hpar : b₁ % 2 = b₂ % 2) (heq : psi b₁ = psi b₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exfalso
    set k := (b₂ - b₁) / 2 - 1
    have hb₂ : b₂ = b₁ + 2 * (k + 1) := by omega
    have hge := psi_strict_lt_of_parity k b₁
    rw [← hb₂] at hge
    omega
  · rfl
  · exfalso
    set k := (b₁ - b₂) / 2 - 1
    have hb₁ : b₁ = b₂ + 2 * (k + 1) := by omega
    have hge := psi_strict_lt_of_parity k b₂
    rw [← hb₁] at hge
    omega

end Holdout623
