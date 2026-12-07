import Holdout623.BottcherAndTelescoping

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-!
# Phase 8B/8C: Exact `{-1, +1, +3}` Digit-Count Decomposition, Rational Slope Irrationality & Multi-Ray / 2D-Cone `AffRLE` Impossibility

This module establishes four structural results advancing the global classification of Holdout #623
and Sibling Holdout #568:

1. **Exact `{-1, +1, +3}` Signed-Ternary Digit Decomposition (`evalDigits13_digits13`,
   `theta_eq_digit_counts`, `deltaA_eq_digit_counts`, `roundsL_eq_digit_counts`,
   `two_minA_le_theta`, `minA_le_of_pow3`)**:
   Every `b : ℕ` admits an explicit LSB-first representation `digits13 b` over `{-1, +1, +3}`
   evaluating to `b` in base `3`. Its digit counts `(nPos1 b, nNeg1 b, nPos3 b)` determine every
   transducer invariant linearly:
   - `theta b   = 4 * nPos1 b + 2 * nNeg1 b`
   - `deltaA b  = nPos3 b - nPos1 b - nNeg1 b`
   - `roundsL b = nPos1 b + nPos3 b`
   - `minA b ≤ nPos1 b + nNeg1 b` and the sharp universal bound `2 * minA b ≤ theta b`
   - Parity-free logarithmic reserve bound: `2 * b ≤ 3 ^ m → minA b ≤ m`.

2. **Rational Eigenvalue Exclusion (`slopeSemigroup_no_parallel_vector`)**:
   Lifts `slopeSemigroup_no_integer_eigenvalue` via Gauss's Rational Root Lemma: no non-empty
   admissible word `w ∈ {cas, turn}^+` maps any positive integer vector `(u, d)` to a parallel
   vector (`(slopeApply w u d).1 * d ≠ (slopeApply w u d).2 * u`).

3. **Unconditional Finite-Union `AffRLE` Impossibility (`no_finite_union_affine_rays_closed_evenNext`)**:
   No non-empty finite union of 1-parameter affine rays `n ↦ .D (a * n + x₀) (c * n + d₀)`
   (including arbitrary finite exception sets via `a = c = 0`) is forward-closed under `evenNext`.
   Eliminates horizontal, vertical, diagonal, and point rays first, then extracts a directed cycle
   in the finite projective slope graph on oblique rays to contradict `slopeSemigroup_no_parallel_vector`.

4. **Unconditional 2-Parameter Diagonal-Straddling Affine Cone Obstruction
   (`affineCone_straddling_contains_unbounded_halt1`)**:
   Combining `halt1_dense_mod2D` with `highLevelNext_eq_none_corridor`, every 2-parameter affine
   lattice cone `(m, n) ↦ .D (a₁ * m + a₂ * n + x₀) (c₁ * m + c₂ * n + d₀)` whose interior straddles
   the diagonal (`c₁ < 2 * a₁` and `2 * a₂ < c₂`) contains unboundedly many 1-step halting states
   (`evenNext = none`), preventing it from serving as a non-halting invariant.
-/

/-! ## 1. Exact `{-1, +1, +3}` Signed-Ternary Digit Representation & Sharp `minA` Bounds -/

/-- Canonical LSB-first signed-ternary expansion of `b : ℕ` over the odd digit alphabet `{-1, +1, +3}`. -/
def digits13 (b : ℕ) : List ℤ :=
  if hb : b = 0 then []
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then (1 : ℤ) :: digits13 j
    else if r = 1 then (-1 : ℤ) :: digits13 (j + 1)
    else (3 : ℤ) :: digits13 j
termination_by b
decreasing_by
  all_goals omega

/-- Base-3 positional evaluation of an LSB-first signed digit list. -/
def evalDigits13 : List ℤ → ℤ
  | [] => 0
  | c :: rest => c + 3 * evalDigits13 rest

/-- Count of `+1` digits (`3 * j + 1`) in `digits13 b`. -/
def nPos1 (b : ℕ) : ℕ :=
  if hb : b = 0 then 0
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then nPos1 j + 1
    else if r = 1 then nPos1 (j + 1)
    else nPos1 j
termination_by b
decreasing_by
  all_goals omega

/-- Count of `-1` digits (`3 * j + 2 = 3 * (j + 1) - 1`) in `digits13 b`. -/
def nNeg1 (b : ℕ) : ℕ :=
  if hb : b = 0 then 0
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then nNeg1 j
    else if r = 1 then nNeg1 (j + 1) + 1
    else nNeg1 j
termination_by b
decreasing_by
  all_goals omega

/-- Count of `+3` digits (`3 * j + 3`) in `digits13 b`. -/
def nPos3 (b : ℕ) : ℕ :=
  if hb : b = 0 then 0
  else
    let j := (b - 1) / 3
    let r := (b - 1) % 3
    if r = 0 then nPos3 j
    else if r = 1 then nPos3 (j + 1)
    else nPos3 j + 1
termination_by b
decreasing_by
  all_goals omega

/-- Total number of `{-1, +1, +3}` digits of `b`. -/
def digitLen13 (b : ℕ) : ℕ :=
  nPos1 b + nNeg1 b + nPos3 b

@[simp] theorem digits13_zero : digits13 0 = [] := by rw [digits13]; simp
theorem digits13_3j1 (j : ℕ) : digits13 (3 * j + 1) = (1 : ℤ) :: digits13 j := by
  rw [digits13]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem digits13_3j2 (j : ℕ) : digits13 (3 * j + 2) = (-1 : ℤ) :: digits13 (j + 1) := by
  rw [digits13]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem digits13_3j3 (j : ℕ) : digits13 (3 * j + 3) = (3 : ℤ) :: digits13 j := by
  rw [digits13]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

@[simp] theorem nPos1_zero : nPos1 0 = 0 := by rw [nPos1]; simp
theorem nPos1_3j1 (j : ℕ) : nPos1 (3 * j + 1) = nPos1 j + 1 := by
  rw [nPos1]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem nPos1_3j2 (j : ℕ) : nPos1 (3 * j + 2) = nPos1 (j + 1) := by
  rw [nPos1]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem nPos1_3j3 (j : ℕ) : nPos1 (3 * j + 3) = nPos1 j := by
  rw [nPos1]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

@[simp] theorem nNeg1_zero : nNeg1 0 = 0 := by rw [nNeg1]; simp
theorem nNeg1_3j1 (j : ℕ) : nNeg1 (3 * j + 1) = nNeg1 j := by
  rw [nNeg1]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem nNeg1_3j2 (j : ℕ) : nNeg1 (3 * j + 2) = nNeg1 (j + 1) + 1 := by
  rw [nNeg1]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem nNeg1_3j3 (j : ℕ) : nNeg1 (3 * j + 3) = nNeg1 j := by
  rw [nNeg1]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

@[simp] theorem nPos3_zero : nPos3 0 = 0 := by rw [nPos3]; simp
theorem nPos3_3j1 (j : ℕ) : nPos3 (3 * j + 1) = nPos3 j := by
  rw [nPos3]; simp [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega]
theorem nPos3_3j2 (j : ℕ) : nPos3 (3 * j + 2) = nPos3 (j + 1) := by
  rw [nPos3]; simp [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]
theorem nPos3_3j3 (j : ℕ) : nPos3 (3 * j + 3) = nPos3 j + 1 := by
  rw [nPos3]; simp [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]

/-- Every entry of `digits13 b` lies in `{-1, +1, +3}`. -/
theorem digits13_mem (b : ℕ) : ∀ {c : ℤ}, c ∈ digits13 b → c = 1 ∨ c = -1 ∨ c = 3 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro c hc
    rcases eq_or_ne b 0 with rfl | hb
    · simp at hc
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, digits13_3j1] at hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact Or.inl rfl
        · exact ih j (by omega) hrest
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, digits13_3j2] at hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact Or.inr (Or.inl rfl)
        · exact ih (j + 1) (by omega) hrest
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, digits13_3j3] at hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact Or.inr (Or.inr rfl)
        · exact ih j (by omega) hrest

/-- **Theorem (`THM-DIGITS13-RECONSTRUCTION`)**:
`digits13 b` evaluates in base `3` to `b` exactly for every `b : ℕ`. -/
theorem evalDigits13_digits13 (b : ℕ) : evalDigits13 (digits13 b) = (b : ℤ) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp [evalDigits13]
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, digits13_3j1, evalDigits13, ih j (by omega)]; push_cast; ring
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, digits13_3j2, evalDigits13, ih (j + 1) (by omega)]; push_cast; ring
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, digits13_3j3, evalDigits13, ih j (by omega)]; push_cast; ring

/-- **Theorem (`THM-DIGITS13-LENGTH`)**:
`(digits13 b).length = digitLen13 b = nPos1 b + nNeg1 b + nPos3 b`. -/
theorem digits13_length (b : ℕ) : (digits13 b).length = digitLen13 b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp [digitLen13]
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, digits13_3j1, List.length_cons, ih j (by omega)]
        dsimp [digitLen13]; rw [nPos1_3j1, nNeg1_3j1, nPos3_3j1]; omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, digits13_3j2, List.length_cons, ih (j + 1) (by omega)]
        dsimp [digitLen13]; rw [nPos1_3j2, nNeg1_3j2, nPos3_3j2]; omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, digits13_3j3, List.length_cons, ih j (by omega)]
        dsimp [digitLen13]; rw [nPos1_3j3, nNeg1_3j3, nPos3_3j3]; omega

/-- **Theorem (`THM-THETA-DIGIT-COUNTS`)**:
Exact linear digit-count formula `theta b = 4 * nPos1 b + 2 * nNeg1 b`. -/
theorem theta_eq_digit_counts (b : ℕ) : theta b = 4 * nPos1 b + 2 * nNeg1 b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, theta_3j1, nPos1_3j1, nNeg1_3j1, ih j (by omega)]; omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, theta_3j2, nPos1_3j2, nNeg1_3j2, ih (j + 1) (by omega)]; omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, theta_3j3, nPos1_3j3, nNeg1_3j3, ih j (by omega)]

/-- **Theorem (`THM-DELTAA-DIGIT-COUNTS`)**:
Exact linear digit-count formula `deltaA b = nPos3 b - nPos1 b - nNeg1 b`. -/
theorem deltaA_eq_digit_counts (b : ℕ) :
    deltaA b = (nPos3 b : ℤ) - (nPos1 b : ℤ) - (nNeg1 b : ℤ) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, deltaA_3j1, nPos3_3j1, nPos1_3j1, nNeg1_3j1, ih j (by omega)]; push_cast; omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, deltaA_3j2, nPos3_3j2, nPos1_3j2, nNeg1_3j2, ih (j + 1) (by omega)]
        push_cast; omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, deltaA_3j3, nPos3_3j3, nPos1_3j3, nNeg1_3j3, ih j (by omega)]; push_cast; omega

/-- **Theorem (`THM-ROUNDSL-DIGIT-COUNTS`)**:
Exact linear digit-count formula `roundsL b = nPos1 b + nPos3 b`. -/
theorem roundsL_eq_digit_counts (b : ℕ) : roundsL b = nPos1 b + nPos3 b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, roundsL_3j1, nPos1_3j1, nPos3_3j1, ih j (by omega)]; omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, roundsL_3j2, nPos1_3j2, nPos3_3j2, ih (j + 1) (by omega)]
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, roundsL_3j3, nPos1_3j3, nPos3_3j3, ih j (by omega)]; omega

/-- Exact upper bound on the zero-underflow reserve `minA b` by the count of negative-`a` digits. -/
theorem minA_le_pos1_add_neg1 (b : ℕ) : minA b ≤ nPos1 b + nNeg1 b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, minA_3j1, nPos1_3j1, nNeg1_3j1]; have := ih j (by omega); omega
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, minA_3j2, nPos1_3j2, nNeg1_3j2]; have := ih (j + 1) (by omega); omega
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, minA_3j3, nPos1_3j3, nNeg1_3j3]; have := ih j (by omega); omega

/-- **Theorem (`THM-TWO-MINA-LE-THETA`)**:
Sharp universal inequality `2 * minA b ≤ theta b` coupling the halting-window width `minA b`
directly to the Böttcher/telescoping digit excess `theta b`. -/
theorem two_minA_le_theta (b : ℕ) : 2 * minA b ≤ theta b := by
  have h1 := minA_le_pos1_add_neg1 b
  have h2 := theta_eq_digit_counts b
  omega

/-- **Theorem (`THM-DIGITLEN13-POW3-SANDWICH`)**:
Sharp base-3 exponential sandwich for the `{-1, +1, +3}` digit length of every `b ≥ 1`:
`3 ^ (digitLen13 b - 1) < 2 * b` and `2 * b + 3 ≤ 3 ^ (digitLen13 b + 1)`. -/
theorem digitLen13_pow3_sandwich : ∀ (b : ℕ), 1 ≤ b →
    1 ≤ digitLen13 b ∧
      3 ^ (digitLen13 b - 1) < 2 * b ∧
      2 * b + 3 ≤ 3 ^ (digitLen13 b + 1) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb1
    set j := (b - 1) / 3
    rcases hmod : (b - 1) % 3 with _ | _ | _
    · have hb_eq : b = 3 * j + 1 := by omega
      have hlen : digitLen13 b = digitLen13 j + 1 := by
        rw [hb_eq]; dsimp [digitLen13]; rw [nPos1_3j1, nNeg1_3j1, nPos3_3j1]; omega
      rcases eq_or_ne j 0 with hj0 | hj
      · rw [hj0] at hlen hb_eq
        rw [hlen, hb_eq]; simp [digitLen13]
      · obtain ⟨h1, hlo, hhi⟩ := ih j (by omega) (by omega)
        rw [hlen]
        refine ⟨by omega, ?_, ?_⟩
        · have hsub : digitLen13 j + 1 - 1 = (digitLen13 j - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]; omega
        · rw [show digitLen13 j + 1 + 1 = (digitLen13 j + 1) + 1 by omega, Nat.pow_succ]
          omega
    · have hb_eq : b = 3 * j + 2 := by omega
      have hlen : digitLen13 b = digitLen13 (j + 1) + 1 := by
        rw [hb_eq]; dsimp [digitLen13]; rw [nPos1_3j2, nNeg1_3j2, nPos3_3j2]; omega
      obtain ⟨h1, hlo, hhi⟩ := ih (j + 1) (by omega) (by omega)
      rw [hlen]
      refine ⟨by omega, ?_, ?_⟩
      · have hsub : digitLen13 (j + 1) + 1 - 1 = (digitLen13 (j + 1) - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        have hlo_ge : 3 ^ (digitLen13 (j + 1) - 1) + 1 ≤ 2 * (j + 1) := by omega
        omega
      · rw [show digitLen13 (j + 1) + 1 + 1 = (digitLen13 (j + 1) + 1) + 1 by omega, Nat.pow_succ]
        omega
    · have hb_eq : b = 3 * j + 3 := by omega
      have hlen : digitLen13 b = digitLen13 j + 1 := by
        rw [hb_eq]; dsimp [digitLen13]; rw [nPos1_3j3, nNeg1_3j3, nPos3_3j3]; omega
      rcases eq_or_ne j 0 with hj0 | hj
      · rw [hj0] at hlen hb_eq
        rw [hlen, hb_eq]; simp [digitLen13]
      · obtain ⟨h1, hlo, hhi⟩ := ih j (by omega) (by omega)
        rw [hlen]
        refine ⟨by omega, ?_, ?_⟩
        · have hsub : digitLen13 j + 1 - 1 = (digitLen13 j - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]; omega
        · rw [show digitLen13 j + 1 + 1 = (digitLen13 j + 1) + 1 by omega, Nat.pow_succ]
          omega

/-- **Theorem (`THM-PARITY-FREE-MINA-POW3`)**:
Parity-free sharp logarithmic reserve bound: whenever `2 * b ≤ 3 ^ m`, `digitLen13 b ≤ m` and
`minA b ≤ m` (strictly refining `minA_le_of_parity_pow3` without parity requirements). -/
theorem minA_le_of_pow3 {m b : ℕ} (hpow : 2 * b ≤ 3 ^ m) :
    digitLen13 b ≤ m ∧ minA b ≤ m := by
  have hmin_le : minA b ≤ digitLen13 b := by
    have := minA_le_pos1_add_neg1 b
    dsimp [digitLen13]; omega
  rcases eq_or_ne b 0 with rfl | hb
  · simp [digitLen13]
  · obtain ⟨h1, hlo, _⟩ := digitLen13_pow3_sandwich b (by omega)
    have hlt_pow : 3 ^ (digitLen13 b - 1) < 3 ^ m := lt_of_lt_of_le hlo hpow
    have hlt_exp : digitLen13 b - 1 < m := by
      by_contra hge
      have hle : m ≤ digitLen13 b - 1 := by omega
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hle
      omega
    exact ⟨by omega, by omega⟩

/-! ## 2. Rational Eigenvalue Exclusion & Finite-Graph Cycle Infrastructure -/

private theorem slopeApply_pos : ∀ (w : List SlopeGen) {u d : ℤ},
    ValidSlopeOrbit w u d → 0 < (slopeApply w u d).1 ∧ 0 < (slopeApply w u d).2
  | [], _, _, hv => by rw [slopeApply_nil]; exact hv
  | .cas :: w, u, d, ⟨_, _, hv'⟩ => by
    rw [slopeApply_cons_cas]; exact slopeApply_pos w hv'
  | .turn :: w, u, d, ⟨_, _, hv'⟩ => by
    rw [slopeApply_cons_turn]; exact slopeApply_pos w hv'

private theorem validSlopeOrbit_pos : ∀ (w : List SlopeGen) {u d : ℤ},
    ValidSlopeOrbit w u d → 0 < u ∧ 0 < d
  | [], _, _, hv => hv
  | .cas :: _, _, _, ⟨hd, hdu, _⟩ => ⟨by omega, hd⟩
  | .turn :: _, _, _, ⟨hu, hud, _⟩ => ⟨hu, by omega⟩

/-- **Theorem (`THM-SLOPE-SEMIGROUP-NO-RATIONAL-EIGENVECTOR`)**:
Lifts `slopeSemigroup_no_integer_eigenvalue` via Gauss's Rational Root Lemma: no non-empty
admissible word `w` in the Cascade/Turnaround semigroup maps any positive integer vector `(u, d)`
to a parallel vector. -/
theorem slopeSemigroup_no_parallel_vector (w : List SlopeGen) {u d : ℤ}
    (hne : w ≠ []) (hv : ValidSlopeOrbit w u d) :
    (slopeApply w u d).1 * d ≠ (slopeApply w u d).2 * u := by
  intro hpar
  obtain ⟨hu, hd⟩ := validSlopeOrbit_pos w hv
  obtain ⟨hu', hd'⟩ := slopeApply_pos w hv
  set u' : ℤ := (slopeApply w u d).1
  set d' : ℤ := (slopeApply w u d).2
  set U : ℕ := u.toNat
  set U' : ℕ := u'.toNat
  have hU_eq : (U : ℤ) = u := Int.toNat_of_nonneg (by omega)
  have hU'_eq : (U' : ℤ) = u' := Int.toNat_of_nonneg (by omega)
  have hU_pos : 0 < U := by omega
  have hU'_pos : 0 < U' := by omega
  set g : ℕ := Nat.gcd U' U
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right U' hU_pos
  set p : ℕ := U' / g
  set q : ℕ := U / g
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hp_mul : g * p = U' := Nat.mul_div_cancel' (Nat.gcd_dvd_left U' U)
  have hq_mul : g * q = U := Nat.mul_div_cancel' (Nat.gcd_dvd_right U' U)
  have hqu' : (q : ℤ) * u' = (p : ℤ) * u := by
    have hmul : (g : ℤ) * ((q : ℤ) * u' - (p : ℤ) * u) = 0 := by
      have hpz : (g : ℤ) * (p : ℤ) = u' := by rw [← hU'_eq]; exact_mod_cast hp_mul
      have hqz : (g : ℤ) * (q : ℤ) = u := by rw [← hU_eq]; exact_mod_cast hq_mul
      calc (g : ℤ) * ((q : ℤ) * u' - (p : ℤ) * u)
          = ((g : ℤ) * (q : ℤ)) * u' - ((g : ℤ) * (p : ℤ)) * u := by ring
        _ = u * u' - u' * u := by rw [hqz, hpz]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hmul with hg0 | hdiff0
    · omega
    · linarith
  have hqd' : (q : ℤ) * d' = (p : ℤ) * d := by
    have hmul : u * ((q : ℤ) * d' - (p : ℤ) * d) = 0 := by
      calc u * ((q : ℤ) * d' - (p : ℤ) * d)
          = (q : ℤ) * (d' * u) - (p : ℤ) * u * d := by ring
        _ = (q : ℤ) * (u' * d) - (q : ℤ) * u' * d := by rw [← hpar, hqu']
        _ = 0 := by ring
    rcases mul_eq_zero.mp hmul with hu0 | hdiff0
    · omega
    · linarith
  -- Characteristic equation on `slopeMat w = (a, b, c, e)` forces `q ∣ p * p`, hence `q = 1`:
  rcases hm : slopeMat w with ⟨a, b, c, e⟩
  have h1 : a * u + b * d = u' := by
    dsimp [u', slopeApply]; rw [hm]
  have h2 : c * u + e * d = d' := by
    dsimp [d', slopeApply]; rw [hm]
  have hch :
      (((p : ℤ) ^ 2 - (a + e) * (p : ℤ) * (q : ℤ) + (a * e - b * c) * (q : ℤ) ^ 2)) * u = 0 := by
    have hid :
        (((p : ℤ) ^ 2 - (a + e) * (p : ℤ) * (q : ℤ) + (a * e - b * c) * (q : ℤ) ^ 2)) * u =
          ((p : ℤ) - e * (q : ℤ)) * ((p : ℤ) * u - (q : ℤ) * (a * u + b * d)) +
            b * (q : ℤ) * ((p : ℤ) * d - (q : ℤ) * (c * u + e * d)) := by ring
    rw [hid, h1, h2, hqu', hqd']; ring
  have hquad :
      (p : ℤ) ^ 2 - (a + e) * (p : ℤ) * (q : ℤ) + (a * e - b * c) * (q : ℤ) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hch with hz | hu0
    · exact hz
    · omega
  have hq_dvd_int : (q : ℤ) ∣ ((p * p : ℕ) : ℤ) := by
    refine ⟨(a + e) * (p : ℤ) - (a * e - b * c) * (q : ℤ), ?_⟩
    push_cast
    linarith
  have hq_dvd_nat : q ∣ p * p := Int.ofNat_dvd.mp hq_dvd_int
  have hcop_sq : Nat.Coprime (p * p) q := Nat.Coprime.mul_left hcop hcop
  have hq_dvd_one : q ∣ 1 := by
    have hgcd : Nat.gcd (p * p) q = 1 := hcop_sq
    rw [← hgcd]
    exact Nat.dvd_gcd hq_dvd_nat (dvd_refl q)
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one hq_dvd_one
  rw [hq1] at hqu' hqd'
  simp only [Nat.cast_one, one_mul] at hqu' hqd'
  have heig : slopeApply w u d = ((p : ℤ) * u, (p : ℤ) * d) := by
    ext
    · exact hqu'
    · exact hqd'
  exact slopeSemigroup_no_integer_eigenvalue w hne hv p heig

theorem slopeApply_append : ∀ (w₁ w₂ : List SlopeGen) (u d : ℤ),
    slopeApply (w₁ ++ w₂) u d = slopeApply w₂ (slopeApply w₁ u d).1 (slopeApply w₁ u d).2
  | [], w₂, u, d => by simp [slopeApply_nil]
  | .cas :: w₁, w₂, u, d => by
    simp only [List.cons_append, slopeApply_cons_cas]
    exact slopeApply_append w₁ w₂ (u - d) (3 * d)
  | .turn :: w₁, w₂, u, d => by
    simp only [List.cons_append, slopeApply_cons_turn]
    exact slopeApply_append w₁ w₂ (d - u) (3 * u)

theorem slopeApply_scale : ∀ (w : List SlopeGen) (k u d : ℤ),
    slopeApply w (k * u) (k * d) = (k * (slopeApply w u d).1, k * (slopeApply w u d).2)
  | [], k, u, d => by simp [slopeApply_nil]
  | .cas :: w, k, u, d => by
    rw [slopeApply_cons_cas, slopeApply_cons_cas]
    have h1 : k * u - k * d = k * (u - d) := by ring
    have h2 : 3 * (k * d) = k * (3 * d) := by ring
    rw [h1, h2]
    exact slopeApply_scale w k (u - d) (3 * d)
  | .turn :: w, k, u, d => by
    rw [slopeApply_cons_turn, slopeApply_cons_turn]
    have h1 : k * d - k * u = k * (d - u) := by ring
    have h2 : 3 * (k * u) = k * (3 * u) := by ring
    rw [h1, h2]
    exact slopeApply_scale w k (d - u) (3 * u)

theorem validSlopeOrbit_scale : ∀ (w : List SlopeGen) {k u d : ℤ},
    0 < k → (ValidSlopeOrbit w (k * u) (k * d) ↔ ValidSlopeOrbit w u d)
  | [], k, u, d, hk => by
    dsimp [ValidSlopeOrbit]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  | .cas :: w, k, u, d, hk => by
    dsimp [ValidSlopeOrbit]
    have h1 : k * u - k * d = k * (u - d) := by ring
    have h2 : 3 * (k * d) = k * (3 * d) := by ring
    rw [h1, h2, validSlopeOrbit_scale w hk]
    constructor <;> rintro ⟨hd, hdu, hv⟩ <;> exact ⟨by nlinarith, by nlinarith, hv⟩
  | .turn :: w, k, u, d, hk => by
    dsimp [ValidSlopeOrbit]
    have h1 : k * d - k * u = k * (d - u) := by ring
    have h2 : 3 * (k * u) = k * (3 * u) := by ring
    rw [h1, h2, validSlopeOrbit_scale w hk]
    constructor <;> rintro ⟨hu, hud, hv⟩ <;> exact ⟨by nlinarith, by nlinarith, hv⟩

private theorem validSlopeOrbit_append : ∀ (w₁ w₂ : List SlopeGen) {u d : ℤ},
    ValidSlopeOrbit w₁ u d →
    ValidSlopeOrbit w₂ (slopeApply w₁ u d).1 (slopeApply w₁ u d).2 →
    ValidSlopeOrbit (w₁ ++ w₂) u d
  | [], w₂, u, d, _, hv₂ => by simpa [slopeApply_nil] using hv₂
  | .cas :: w₁, w₂, u, d, ⟨hd, hdu, hv₁⟩, hv₂ => by
    rw [List.cons_append]
    refine ⟨hd, hdu, validSlopeOrbit_append w₁ w₂ hv₁ ?_⟩
    simpa [slopeApply_cons_cas] using hv₂
  | .turn :: w₁, w₂, u, d, ⟨hu, hud, hv₁⟩, hv₂ => by
    rw [List.cons_append]
    refine ⟨hu, hud, validSlopeOrbit_append w₁ w₂ hv₁ ?_⟩
    simpa [slopeApply_cons_turn] using hv₂

/-- Elementary finite-set pigeonhole: any endomap `f : Fin N → Fin N` (`N ≥ 1`) has a periodic point. -/
private theorem exists_cycle_fin {N : ℕ} (hN : 0 < N) (f : Fin N → Fin N) :
    ∃ i : Fin N, ∃ L : ℕ, 0 < L ∧ f^[L] i = i := by
  let x0 : Fin N := ⟨0, hN⟩
  let seq : Fin (N + 1) → Fin N := fun t => f^[t.1] x0
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨t1, t2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
  have hlt_or : t1.1 < t2.1 ∨ t2.1 < t1.1 := by
    rcases lt_trichotomy t1.1 t2.1 with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) hne
    · exact Or.inr h
  rcases hlt_or with hlt | hlt
  · refine ⟨f^[t1.1] x0, t2.1 - t1.1, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show t2.1 - t1.1 + t1.1 = t2.1 by omega]
    exact heq.symm
  · refine ⟨f^[t2.1] x0, t1.1 - t2.1, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show t1.1 - t2.1 + t2.1 = t1.1 by omega]
    exact heq

/-! ## 3. Unconditional Impossibility of Finite Unions of 1-Parameter Affine Rays (`AffRLE`) -/

/-- A 1-parameter affine ray `n ↦ .D (a * n + x₀) (c * n + d₀)` in `EvenState`.
Degenerate rays (`a = 0, c = 0`) represent arbitrary finite exception points. -/
structure AffineRay where
  a : ℕ
  c : ℕ
  x₀ : ℕ
  d₀ : ℕ
  deriving DecidableEq, Repr

/-- Evaluation of an `AffineRay` at parameter `n : ℕ`. -/
def AffineRay.eval (r : AffineRay) (n : ℕ) : EvenState :=
  .D (r.a * n + r.x₀) (r.c * n + r.d₀)

private theorem exists_max_nat_on_list {α : Type*} (l : List α) (hne : l ≠ []) (f : α → ℕ) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    rcases tl with _ | ⟨hd', tl'⟩
    · exact ⟨hd, by simp, fun y hy => by simp at hy; subst hy; exact le_refl _⟩
    · obtain ⟨m, hm_mem, hm_max⟩ := ih (by simp)
      by_cases hcmp : f m ≤ f hd
      · refine ⟨hd, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_refl _
        · exact le_trans (hm_max y hy') hcmp
      · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hm_max y hy'

private theorem two_mul_add_one_le_pow3_dc : ∀ k : ℕ, 2 * k + 1 ≤ 3 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := two_mul_add_one_le_pow3_dc k
    rw [Nat.pow_succ]; omega

private theorem sq_lt_pow3_dc {k : ℕ} (hk : 10 ≤ k) : k * k < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [Nat.pow_succ]; nlinarith

private theorem two_mul_succ_lt_pow3_even : ∀ x : ℕ, 2 * x * (x + 1) < 3 ^ (2 * x + 2)
  | 0 => by decide
  | x + 1 => by
    have ih := two_mul_succ_lt_pow3_even x
    have hpow : 3 ^ (2 * (x + 1) + 2) = 9 * 3 ^ (2 * x + 2) := by
      rw [show 2 * (x + 1) + 2 = (2 * x + 2) + 2 by omega, pow_add]; ring
    rw [hpow]
    have hge9 : 9 ≤ 3 ^ (2 * x + 2) := by
      have : 3 ^ 2 ≤ 3 ^ (2 * x + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    nlinarith

private theorem d_lt_tauCas_dc (d : ℕ) : d < tauCas d := by
  unfold tauCas psi
  split_ifs <;> omega

/-- Pure-arithmetic contradiction helper for oblique Turnaround ray images landing on ray `r'`. -/
private theorem oblique_turn_cross_zero
    (a c x₀ d₀ a' c' x₀' d₀' k n th_n rl_n δ : ℕ) (eα eβ da_z : ℤ)
    (hk_lin : 20 * (a + c + x₀ + d₀ + a' + c' + x₀' + d₀') + 30 ≤ k)
    (hn_ge_sq : 2 * (k * k) < n)
    (heα_b : 1 ≤ eα ∧ eα ≤ 4)
    (heβ_b : -1 ≤ eβ ∧ eβ ≤ 1)
    (hth_le8 : th_n ≤ 8 * k)
    (hrl_le4 : rl_n ≤ 4 * k)
    (hδ_le : δ ≤ 3)
    (hr_raw : 2 * da_z + (th_n : ℤ) = 2 * (rl_n : ℤ))
    (hlhs2 :
      2 * (2 * (a' : ℤ) * (3 * (2 * ((a * n + x₀ : ℕ) : ℤ) + eβ) + (th_n : ℤ) + (δ : ℤ)) -
        (c' : ℤ) * ((((c * n + d₀ : ℕ) : ℤ) - 2 * ((a * n + x₀ : ℕ) : ℤ)) + eα) -
        (2 * (a' : ℤ) * d₀' - 2 * (c' : ℤ) * x₀')) - (c' : ℤ) * (2 * da_z) = 0) :
    2 * (a' : ℤ) * (6 * (a : ℤ)) = (c' : ℤ) * ((c : ℤ) - 2 * (a : ℤ)) := by
  set I : ℤ := 2 * (a' : ℤ) * (6 * (a : ℤ)) - (c' : ℤ) * ((c : ℤ) - 2 * (a : ℤ))
  by_contra hne_eq
  have hI_ne : I ≠ 0 := by dsimp [I]; omega
  have hI_abs : 1 ≤ |I| := by
    rcases lt_or_gt_of_ne hI_ne with hneg | hpos
    · rw [abs_of_neg hneg]; omega
    · rw [abs_of_pos hpos]; omega
  have h2da : 2 * da_z = 2 * (rl_n : ℤ) - (th_n : ℤ) := by linarith
  have h2In_eq :
      2 * I * (n : ℤ) +
        (12 * (a' : ℤ) * eβ + 4 * (a' : ℤ) * (th_n : ℤ) + 4 * (a' : ℤ) * (δ : ℤ) -
          2 * (c' : ℤ) * eα - (c' : ℤ) * (2 * (rl_n : ℤ) - (th_n : ℤ)) +
          24 * (a' : ℤ) * x₀ - 2 * (c' : ℤ) * d₀ + 4 * (c' : ℤ) * x₀ -
          4 * (a' : ℤ) * d₀' + 4 * (c' : ℤ) * x₀') = 0 := by
    have hbase :
        2 * (2 * (a' : ℤ) * (3 * (2 * ((a * n + x₀ : ℕ) : ℤ) + eβ) + (th_n : ℤ) + (δ : ℤ)) -
          (c' : ℤ) * ((((c * n + d₀ : ℕ) : ℤ) - 2 * ((a * n + x₀ : ℕ) : ℤ)) + eα) -
          (2 * (a' : ℤ) * d₀' - 2 * (c' : ℤ) * x₀')) - (c' : ℤ) * (2 * da_z) =
        2 * I * (n : ℤ) +
          (12 * (a' : ℤ) * eβ + 4 * (a' : ℤ) * (th_n : ℤ) + 4 * (a' : ℤ) * (δ : ℤ) -
            2 * (c' : ℤ) * eα - (c' : ℤ) * (2 * da_z) +
            24 * (a' : ℤ) * x₀ - 2 * (c' : ℤ) * d₀ + 4 * (c' : ℤ) * x₀ -
            4 * (a' : ℤ) * d₀' + 4 * (c' : ℤ) * x₀') := by
      dsimp [I]; ring
    rw [hlhs2, h2da] at hbase
    exact hbase.symm
  have hth_z : 0 ≤ (th_n : ℤ) ∧ (th_n : ℤ) ≤ 8 * (k : ℤ) :=
    ⟨by positivity, by exact_mod_cast hth_le8⟩
  have hrl_z : 0 ≤ (rl_n : ℤ) ∧ (rl_n : ℤ) ≤ 4 * (k : ℤ) :=
    ⟨by positivity, by exact_mod_cast hrl_le4⟩
  have hδ_z : 0 ≤ (δ : ℤ) ∧ (δ : ℤ) ≤ 3 :=
    ⟨by positivity, by exact_mod_cast hδ_le⟩
  have ha'12 : (0 : ℤ) ≤ 12 * a' := by positivity
  have ha'4 : (0 : ℤ) ≤ 4 * a' := by positivity
  have hc'2 : (0 : ℤ) ≤ 2 * c' := by positivity
  have hc'_nn : (0 : ℤ) ≤ c' := by positivity
  have hb1a := mul_le_mul_of_nonneg_left heβ_b.1 ha'12
  rw [show 12 * (a' : ℤ) * (-1 : ℤ) = -12 * (a' : ℤ) by ring] at hb1a
  have hb1b := mul_le_mul_of_nonneg_left heβ_b.2 ha'12; rw [mul_one] at hb1b
  have hb2a : 0 ≤ 4 * (a' : ℤ) * (th_n : ℤ) := by positivity
  have hb2b := mul_le_mul_of_nonneg_left hth_z.2 ha'4
  rw [show 4 * (a' : ℤ) * (8 * (k : ℤ)) = 32 * (a' : ℤ) * k by ring] at hb2b
  have hb3a : 0 ≤ 4 * (a' : ℤ) * (δ : ℤ) := by positivity
  have hb3b := mul_le_mul_of_nonneg_left hδ_z.2 ha'4
  rw [show 4 * (a' : ℤ) * (3 : ℤ) = 12 * (a' : ℤ) by ring] at hb3b
  have hb4a := mul_le_mul_of_nonneg_left heα_b.1 hc'2; rw [mul_one] at hb4a
  have hb4b := mul_le_mul_of_nonneg_left heα_b.2 hc'2
  rw [show 2 * (c' : ℤ) * (4 : ℤ) = 8 * (c' : ℤ) by ring] at hb4b
  have hrl_th_lo : -8 * (k : ℤ) ≤ 2 * (rl_n : ℤ) - (th_n : ℤ) := by linarith [hrl_z.1, hth_z.2]
  have hrl_th_hi : 2 * (rl_n : ℤ) - (th_n : ℤ) ≤ 8 * (k : ℤ) := by linarith [hrl_z.2, hth_z.1]
  have hb5a := mul_le_mul_of_nonneg_left hrl_th_lo hc'_nn
  rw [show (c' : ℤ) * (-8 * (k : ℤ)) = -8 * (c' : ℤ) * k by ring] at hb5a
  have hb5b := mul_le_mul_of_nonneg_left hrl_th_hi hc'_nn
  rw [show (c' : ℤ) * (8 * (k : ℤ)) = 8 * (c' : ℤ) * k by ring] at hb5b
  have hnn1 : (0 : ℤ) ≤ 24 * a' * x₀ := by positivity
  have hnn2 : (0 : ℤ) ≤ 2 * c' * d₀ := by positivity
  have hnn3 : (0 : ℤ) ≤ 4 * c' * x₀ := by positivity
  have hnn4 : (0 : ℤ) ≤ 4 * a' * d₀' := by positivity
  have hnn5 : (0 : ℤ) ≤ 4 * c' * x₀' := by positivity
  have herr2 :
      |2 * I * (n : ℤ)| ≤
        32 * (a' : ℤ) * k + 8 * (c' : ℤ) * k + 24 * a' + 8 * c' +
          24 * a' * x₀ + 2 * c' * d₀ + 4 * c' * x₀ + 4 * a' * d₀' + 4 * c' * x₀' := by
    rw [abs_le]; constructor <;> linarith
  have hk_lin_z :
      20 * ((a : ℤ) + c + x₀ + d₀ + a' + c' + x₀' + d₀') + 30 ≤ k := by
    exact_mod_cast hk_lin
  have hk_nn : (0 : ℤ) ≤ k := by linarith only [hk_lin_z]
  have h1 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (x₀ : ℤ) ≤ k) (by positivity : (0 : ℤ) ≤ 24 * a')
  have h2 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (d₀ : ℤ) ≤ k) hc'2
  have h3 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (x₀ : ℤ) ≤ k) (by positivity : (0 : ℤ) ≤ 4 * c')
  have h4 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (d₀' : ℤ) ≤ k) ha'4
  have h5 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (x₀' : ℤ) ≤ k) (by positivity : (0 : ℤ) ≤ 4 * c')
  have hlin_const : 24 * (a' : ℤ) + 8 * (c' : ℤ) ≤ 3 * (k : ℤ) := by linarith only [hk_lin_z]
  have h3k_le : 3 * (k : ℤ) ≤ (k : ℤ) * k :=
    mul_le_mul_of_nonneg_right (by linarith only [hk_lin_z] : (3 : ℤ) ≤ k) hk_nn
  have hsum_k : 60 * (a' : ℤ) + 18 * (c' : ℤ) ≤ 3 * (k : ℤ) := by linarith only [hk_lin_z]
  have hprod_k := mul_le_mul_of_nonneg_right hsum_k hk_nn
  rw [add_mul] at hprod_k
  have hk_sq_eq : ((k * k : ℕ) : ℤ) = (k : ℤ) * k := by push_cast; ring
  have hk_poly2 :
      32 * (a' : ℤ) * k + 8 * (c' : ℤ) * k + 24 * a' + 8 * c' +
        24 * a' * x₀ + 2 * c' * d₀ + 4 * c' * x₀ + 4 * a' * d₀' + 4 * c' * x₀' ≤
      4 * ((k * k : ℕ) : ℤ) := by
    rw [hk_sq_eq]
    linarith only [h1, h2, h3, h4, h5, hlin_const, h3k_le, hprod_k]
  have hn_z : 2 * ((k * k : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hn_ge_sq
  have hIn_lb : 2 * (n : ℤ) ≤ |2 * I * (n : ℤ)| := by
    rw [show 2 * I * (n : ℤ) = I * (2 * (n : ℤ)) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (n : ℤ))]
    have hmul := mul_le_mul_of_nonneg_right hI_abs (by positivity : (0 : ℤ) ≤ 2 * (n : ℤ))
    linarith only [hmul]
  linarith only [herr2, hk_poly2, hn_z, hIn_lb]

/-- Pure-arithmetic contradiction helper for oblique Cascade ray images landing on ray `r'`. -/
private theorem oblique_cas_cross_zero
    (a c x₀ d₀ a' c' x₀' d₀' k n th_n rl_n δ e_off eβ : ℕ) (da_z : ℤ)
    (hk_lin : 20 * (a + c + x₀ + d₀ + a' + c' + x₀' + d₀') + 30 ≤ k)
    (hn_ge_sq : 2 * (k * k) < n)
    (he_off_le : e_off ≤ 5)
    (heβ_le : eβ ≤ 3)
    (hth_le8 : th_n ≤ 8 * k)
    (hrl_le4 : rl_n ≤ 4 * k)
    (hδ_le : δ ≤ 5)
    (hr_raw : 2 * da_z + (th_n : ℤ) = 2 * (rl_n : ℤ))
    (hlhs2 :
      2 * (2 * (a' : ℤ) * (3 * (((c * n + d₀ : ℕ) : ℤ) + (eβ : ℤ)) + (th_n : ℤ) + (δ : ℤ)) -
        (c' : ℤ) * ((2 * ((a * n + x₀ : ℕ) : ℤ) - ((c * n + d₀ : ℕ) : ℤ)) - (e_off : ℤ)) -
        (2 * (a' : ℤ) * d₀' - 2 * (c' : ℤ) * x₀')) - (c' : ℤ) * (2 * da_z) = 0) :
    2 * (a' : ℤ) * (3 * (c : ℤ)) = (c' : ℤ) * (2 * (a : ℤ) - (c : ℤ)) := by
  set I : ℤ := 2 * (a' : ℤ) * (3 * (c : ℤ)) - (c' : ℤ) * (2 * (a : ℤ) - (c : ℤ))
  by_contra hne_eq
  have hI_ne : I ≠ 0 := by dsimp [I]; omega
  have hI_abs : 1 ≤ |I| := by
    rcases lt_or_gt_of_ne hI_ne with hneg | hpos
    · rw [abs_of_neg hneg]; omega
    · rw [abs_of_pos hpos]; omega
  have h2da : 2 * da_z = 2 * (rl_n : ℤ) - (th_n : ℤ) := by linarith only [hr_raw]
  have h2In_eq :
      2 * I * (n : ℤ) +
        (12 * (a' : ℤ) * (eβ : ℤ) + 4 * (a' : ℤ) * (th_n : ℤ) + 4 * (a' : ℤ) * (δ : ℤ) +
          2 * (c' : ℤ) * (e_off : ℤ) - (c' : ℤ) * (2 * (rl_n : ℤ) - (th_n : ℤ)) +
          12 * (a' : ℤ) * d₀ - 4 * (c' : ℤ) * x₀ + 2 * (c' : ℤ) * d₀ -
          4 * (a' : ℤ) * d₀' + 4 * (c' : ℤ) * x₀') = 0 := by
    have hbase :
        2 * (2 * (a' : ℤ) * (3 * (((c * n + d₀ : ℕ) : ℤ) + (eβ : ℤ)) + (th_n : ℤ) + (δ : ℤ)) -
          (c' : ℤ) * ((2 * ((a * n + x₀ : ℕ) : ℤ) - ((c * n + d₀ : ℕ) : ℤ)) - (e_off : ℤ)) -
          (2 * (a' : ℤ) * d₀' - 2 * (c' : ℤ) * x₀')) - (c' : ℤ) * (2 * da_z) =
        2 * I * (n : ℤ) +
          (12 * (a' : ℤ) * (eβ : ℤ) + 4 * (a' : ℤ) * (th_n : ℤ) + 4 * (a' : ℤ) * (δ : ℤ) +
            2 * (c' : ℤ) * (e_off : ℤ) - (c' : ℤ) * (2 * da_z) +
            12 * (a' : ℤ) * d₀ - 4 * (c' : ℤ) * x₀ + 2 * (c' : ℤ) * d₀ -
            4 * (a' : ℤ) * d₀' + 4 * (c' : ℤ) * x₀') := by
      dsimp [I]; ring
    rw [hlhs2, h2da] at hbase
    exact hbase.symm
  have hth_z : 0 ≤ (th_n : ℤ) ∧ (th_n : ℤ) ≤ 8 * (k : ℤ) :=
    ⟨by positivity, by exact_mod_cast hth_le8⟩
  have hrl_z : 0 ≤ (rl_n : ℤ) ∧ (rl_n : ℤ) ≤ 4 * (k : ℤ) :=
    ⟨by positivity, by exact_mod_cast hrl_le4⟩
  have hδ_z : 0 ≤ (δ : ℤ) ∧ (δ : ℤ) ≤ 5 :=
    ⟨by positivity, by exact_mod_cast hδ_le⟩
  have heβ_z : 0 ≤ (eβ : ℤ) ∧ (eβ : ℤ) ≤ 3 :=
    ⟨by positivity, by exact_mod_cast heβ_le⟩
  have he_off_z : 0 ≤ (e_off : ℤ) ∧ (e_off : ℤ) ≤ 5 :=
    ⟨by positivity, by exact_mod_cast he_off_le⟩
  have ha'12 : (0 : ℤ) ≤ 12 * a' := by positivity
  have ha'4 : (0 : ℤ) ≤ 4 * a' := by positivity
  have hc'2 : (0 : ℤ) ≤ 2 * c' := by positivity
  have hc'_nn : (0 : ℤ) ≤ c' := by positivity
  have hb1a : 0 ≤ 12 * (a' : ℤ) * (eβ : ℤ) := by positivity
  have hb1b := mul_le_mul_of_nonneg_left heβ_z.2 ha'12
  rw [show 12 * (a' : ℤ) * (3 : ℤ) = 36 * (a' : ℤ) by ring] at hb1b
  have hb2a : 0 ≤ 4 * (a' : ℤ) * (th_n : ℤ) := by positivity
  have hb2b := mul_le_mul_of_nonneg_left hth_z.2 ha'4
  rw [show 4 * (a' : ℤ) * (8 * (k : ℤ)) = 32 * (a' : ℤ) * k by ring] at hb2b
  have hb3a : 0 ≤ 4 * (a' : ℤ) * (δ : ℤ) := by positivity
  have hb3b := mul_le_mul_of_nonneg_left hδ_z.2 ha'4
  rw [show 4 * (a' : ℤ) * (5 : ℤ) = 20 * (a' : ℤ) by ring] at hb3b
  have hb4a : 0 ≤ 2 * (c' : ℤ) * (e_off : ℤ) := by positivity
  have hb4b := mul_le_mul_of_nonneg_left he_off_z.2 hc'2
  rw [show 2 * (c' : ℤ) * (5 : ℤ) = 10 * (c' : ℤ) by ring] at hb4b
  have hrl_th_lo : -8 * (k : ℤ) ≤ 2 * (rl_n : ℤ) - (th_n : ℤ) := by linarith only [hrl_z.1, hth_z.2]
  have hrl_th_hi : 2 * (rl_n : ℤ) - (th_n : ℤ) ≤ 8 * (k : ℤ) := by linarith only [hrl_z.2, hth_z.1]
  have hb5a := mul_le_mul_of_nonneg_left hrl_th_lo hc'_nn
  rw [show (c' : ℤ) * (-8 * (k : ℤ)) = -8 * (c' : ℤ) * k by ring] at hb5a
  have hb5b := mul_le_mul_of_nonneg_left hrl_th_hi hc'_nn
  rw [show (c' : ℤ) * (8 * (k : ℤ)) = 8 * (c' : ℤ) * k by ring] at hb5b
  have hnn1 : (0 : ℤ) ≤ 12 * a' * d₀ := by positivity
  have hnn2 : (0 : ℤ) ≤ 4 * c' * x₀ := by positivity
  have hnn3 : (0 : ℤ) ≤ 2 * c' * d₀ := by positivity
  have hnn4 : (0 : ℤ) ≤ 4 * a' * d₀' := by positivity
  have hnn5 : (0 : ℤ) ≤ 4 * c' * x₀' := by positivity
  have hnn_k : (0 : ℤ) ≤ 32 * a' * k := by positivity
  have herr2 :
      |2 * I * (n : ℤ)| ≤
        32 * (a' : ℤ) * k + 8 * (c' : ℤ) * k + 56 * a' + 10 * c' +
          12 * a' * d₀ + 4 * c' * x₀ + 2 * c' * d₀ + 4 * a' * d₀' + 4 * c' * x₀' := by
    rw [abs_le]
    constructor
    · linarith only [h2In_eq, hb1b, hb2b, hb3b, hb4b, hb5a, hnn1, hnn2, hnn3, hnn4, hnn5]
    · linarith only [h2In_eq, hb1a, hb2a, hb3a, hb4a, hb5b, hnn1, hnn2, hnn3, hnn4, hnn5, hnn_k, ha'12, hc'2]
  have hk_lin_z :
      20 * ((a : ℤ) + c + x₀ + d₀ + a' + c' + x₀' + d₀') + 30 ≤ k := by
    exact_mod_cast hk_lin
  have hk_nn : (0 : ℤ) ≤ k := by linarith only [hk_lin_z]
  have h1 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (d₀ : ℤ) ≤ k) ha'12
  have h2 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (x₀ : ℤ) ≤ k) (by positivity : (0 : ℤ) ≤ 4 * c')
  have h3 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (d₀ : ℤ) ≤ k) hc'2
  have h4 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (d₀' : ℤ) ≤ k) ha'4
  have h5 := mul_le_mul_of_nonneg_left (by linarith only [hk_lin_z] : (x₀' : ℤ) ≤ k) (by positivity : (0 : ℤ) ≤ 4 * c')
  have hlin_const : 56 * (a' : ℤ) + 10 * (c' : ℤ) ≤ 3 * (k : ℤ) := by linarith only [hk_lin_z]
  have h3k_le : 3 * (k : ℤ) ≤ (k : ℤ) * k :=
    mul_le_mul_of_nonneg_right (by linarith only [hk_lin_z] : (3 : ℤ) ≤ k) hk_nn
  have hsum_k2 : 48 * (a' : ℤ) + 18 * (c' : ℤ) ≤ 3 * (k : ℤ) := by linarith only [hk_lin_z]
  have hprod_k2 := mul_le_mul_of_nonneg_right hsum_k2 hk_nn
  rw [add_mul] at hprod_k2
  have hk_sq_eq : ((k * k : ℕ) : ℤ) = (k : ℤ) * k := by push_cast; ring
  have hk_poly2 :
      32 * (a' : ℤ) * k + 8 * (c' : ℤ) * k + 56 * a' + 10 * c' +
        12 * a' * d₀ + 4 * c' * x₀ + 2 * c' * d₀ + 4 * a' * d₀' + 4 * c' * x₀' ≤
      4 * ((k * k : ℕ) : ℤ) := by
    rw [hk_sq_eq]
    linarith only [h1, h2, h3, h4, h5, hlin_const, h3k_le, hprod_k2]
  have hn_z : 2 * ((k * k : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hn_ge_sq
  have hIn_lb : 2 * (n : ℤ) ≤ |2 * I * (n : ℤ)| := by
    rw [show 2 * I * (n : ℤ) = I * (2 * (n : ℤ)) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (n : ℤ))]
    have hmul := mul_le_mul_of_nonneg_right hI_abs (by positivity : (0 : ℤ) ≤ 2 * (n : ℤ))
    linarith only [hmul]
  linarith only [herr2, hk_poly2, hn_z, hIn_lb]

private theorem no_horizontal_ray_in_closed {rays : List AffineRay}
    (hclosed : ∀ r ∈ rays, ∀ n : ℕ, ∃ r' ∈ rays, ∃ m : ℕ,
      evenNext (r.eval n) = some (r'.eval m)) :
    ∀ r ∈ rays, ¬ (0 < r.a ∧ r.c = 0) := by
  intro r hr ⟨ha_pos, hc0⟩
  let hlist := rays.filter (fun q => decide (0 < q.a ∧ q.c = 0))
  have hh_ne : hlist ≠ [] := by
    intro hemp
    have hmem : r ∈ hlist := List.mem_filter.mpr ⟨hr, by simp [ha_pos, hc0]⟩
    rw [hemp] at hmem; cases hmem
  obtain ⟨rmax, hrmax_mem, hrmax_ge⟩ := exists_max_nat_on_list hlist hh_ne (fun q => q.d₀)
  have hrmax_in : rmax ∈ rays := (List.mem_filter.mp hrmax_mem).1
  have hrmax_prop : 0 < rmax.a ∧ rmax.c = 0 := by
    simpa using (List.mem_filter.mp hrmax_mem).2
  obtain ⟨ha_max, hc_max⟩ := hrmax_prop
  set D_tgt := tauCas rmax.d₀
  have hD_gt : rmax.d₀ < D_tgt := d_lt_tauCas_dc rmax.d₀
  -- Bound `x'` on all rays `r' ∈ rays` when `d' = D_tgt` and `r'.c > 0 ∨ r'.a = 0`:
  obtain ⟨rmaxX, _, hrmaxX_ge⟩ :=
    exists_max_nat_on_list rays (by intro hemp; rw [hemp] at hr; cases hr)
      (fun q => q.a * D_tgt + q.x₀)
  set X_bnd := rmaxX.a * D_tgt + rmaxX.x₀ + 1
  set n := casOffset rmax.d₀ + minA (casBeta rmax.d₀) + 2 * X_bnd + 2 * casBeta rmax.d₀ + 10
  obtain ⟨r', hr', m, hm⟩ := hclosed rmax hrmax_in n
  dsimp [AffineRay.eval] at hm
  rw [hc_max, Nat.zero_mul, Nat.zero_add] at hm
  have h2x_ge :
      casOffset rmax.d₀ + minA (casBeta rmax.d₀) + 2 * X_bnd + 2 * casBeta rmax.d₀ ≤
        2 * (rmax.a * n + rmax.x₀) := by
    dsimp [n]; nlinarith
  have hcas : casOffset rmax.d₀ ≤ 2 * (rmax.a * n + rmax.x₀) := by omega
  have hmin : minA (casBeta rmax.d₀) ≤ 2 * (rmax.a * n + rmax.x₀) - casOffset rmax.d₀ := by omega
  rw [evenNext_cascade_eq_drainBEven hcas] at hm
  dsimp [drainBEven] at hm
  obtain ⟨hdr_eq, hnn_da, _⟩ :=
    drainB_eq_of_ge_minA (casBeta rmax.d₀)
      (2 * (rmax.a * n + rmax.x₀) - casOffset rmax.d₀) (casDeltaInit rmax.d₀) hmin
  rw [hdr_eq] at hm
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hm
  obtain ⟨hx_eq, hd_eq⟩ := hm
  have hd_tau : psi (casBeta rmax.d₀) + casDeltaInit rmax.d₀ = D_tgt := by
    dsimp [D_tgt]; unfold tauCas casBeta casDeltaInit; split_ifs <;> rfl
  rw [hd_tau] at hd_eq
  have hda_lb := (deltaA_linear_bounds (casBeta rmax.d₀)).1
  have hx_ge : X_bnd ≤ r'.a * m + r'.x₀ := by
    have hpar_ab : (2 * (rmax.a * n + rmax.x₀) - casOffset rmax.d₀) % 2 = casBeta rmax.d₀ % 2 := by
      have := casOffset_even rmax.d₀
      have := casBeta_even rmax.d₀
      omega
    have hda_par := deltaA_parity (casBeta rmax.d₀)
    generalize deltaA (casBeta rmax.d₀) = da at hx_eq hnn_da hda_lb hda_par
    omega
  rcases eq_or_ne r'.c 0 with hc'0 | hc'_pos
  · rw [hc'0, Nat.zero_mul, Nat.zero_add] at hd_eq
    rcases eq_or_ne r'.a 0 with ha'0 | ha'_pos
    · rw [ha'0, Nat.zero_mul, Nat.zero_add] at hx_ge
      have hle := hrmaxX_ge r' hr'
      dsimp [X_bnd] at hx_ge; omega
    · have hr'_in : r' ∈ hlist := List.mem_filter.mpr ⟨hr', by simp [Nat.pos_of_ne_zero ha'_pos, hc'0]⟩
      have hle := hrmax_ge r' hr'_in
      omega
  · have hm_le : m ≤ D_tgt := by
      have hc1 : 1 ≤ r'.c := by omega
      nlinarith
    have hx_ub : r'.a * m + r'.x₀ ≤ r'.a * D_tgt + r'.x₀ := by
      have := Nat.mul_le_mul_left r'.a hm_le; omega
    have hle := hrmaxX_ge r' hr'
    dsimp [X_bnd] at hx_ge; omega

private theorem no_vertical_ray_in_closed {rays : List AffineRay}
    (hclosed : ∀ r ∈ rays, ∀ n : ℕ, ∃ r' ∈ rays, ∃ m : ℕ,
      evenNext (r.eval n) = some (r'.eval m)) :
    ∀ r ∈ rays, ¬ (r.a = 0 ∧ 0 < r.c) := by
  intro r hr ⟨ha0, hc_pos⟩
  have hno_horiz := no_horizontal_ray_in_closed hclosed
  set D_max := psi (2 * r.x₀ + 1) + psi (2 * r.x₀ - 1) + 20
  obtain ⟨rmaxX, _, hrmaxX_ge⟩ :=
    exists_max_nat_on_list rays (by intro hemp; rw [hemp] at hr; cases hr)
      (fun q => q.a * D_max + q.x₀)
  set X_bnd := rmaxX.a * D_max + rmaxX.x₀ + 1
  set n := 4 * r.x₀ + 2 * X_bnd + 40
  obtain ⟨r', hr', m, hm⟩ := hclosed r hr n
  dsimp [AffineRay.eval] at hm
  rw [ha0, Nat.zero_mul, Nat.zero_add] at hm
  set dn := r.c * n + r.d₀
  have hdn_ge : 4 * r.x₀ + 2 * X_bnd + 40 ≤ dn := by dsimp [dn, n]; nlinarith
  have hx_d_bounds : X_bnd ≤ r'.a * m + r'.x₀ ∧ r'.c * m + r'.d₀ ≤ D_max := by
    by_cases hbase : r.x₀ = 0 ∧ dn % 2 = 1
    · rcases hbase with ⟨hx0_eq, hpar⟩
      rw [hx0_eq] at hm hdn_ge
      dsimp [evenNext] at hm
      simp only [hpar, and_self, ↓reduceIte, Option.some.injEq, EvenState.D.injEq] at hm
      dsimp [D_max]; omega
    · dsimp [evenNext] at hm
      simp only [hbase, ↓reduceIte] at hm
      have hexists_v :
          ∃ α β δ : ℕ,
            dn + 1 ≤ α + 2 * r.x₀ ∧ β ≤ 2 * r.x₀ + 1 ∧ δ ≤ 3 ∧
            (β = 2 * r.x₀ - 1 ∨ β = 2 * r.x₀ + 1) ∧ α % 2 = β % 2 ∧
            drainBEven α β δ = some (.D (r'.a * m + r'.x₀) (r'.c * m + r'.d₀)) := by
        split_ifs at hm with h1 h2 h3
        · exfalso; omega
        · exact ⟨dn + 4 - 2 * r.x₀, 2 * r.x₀ - 1, 3, by omega, by omega, by omega,
            Or.inl rfl, by omega, hm⟩
        · exfalso; omega
        · exact ⟨dn + 1 - 2 * r.x₀, 2 * r.x₀ + 1, 0, by omega, by omega, by omega,
            Or.inr rfl, by omega, hm⟩
      obtain ⟨α, β, δ, hα_lb, hβ_ub, hδ_le, hβ_or, hpar_ab, hdr⟩ := hexists_v
      have hma : minA β ≤ α := le_trans (minA_le_self β) (by omega)
      dsimp [drainBEven] at hdr
      obtain ⟨hdr_eq, hnn_da, _⟩ := drainB_eq_of_ge_minA β α δ hma
      rw [hdr_eq] at hdr
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hdr
      obtain ⟨hx_out, hd_out⟩ := hdr
      have hda_lb := (deltaA_linear_bounds β).1
      have hda_par := deltaA_parity β
      have hd_le : r'.c * m + r'.d₀ ≤ D_max := by
        dsimp [D_max]
        rcases hβ_or with rfl | rfl <;> omega
      have hx_ge : X_bnd ≤ r'.a * m + r'.x₀ := by
        generalize deltaA β = da at hx_out hnn_da hda_lb hda_par
        omega
      exact ⟨hx_ge, hd_le⟩
  obtain ⟨hx_ge, hd_le⟩ := hx_d_bounds
  rcases eq_or_ne r'.c 0 with hc'0 | hc'_pos
  · rcases eq_or_ne r'.a 0 with ha'0 | ha'_pos
    · rw [ha'0, Nat.zero_mul, Nat.zero_add] at hx_ge
      have hle := hrmaxX_ge r' hr'
      dsimp [X_bnd] at hx_ge; omega
    · exact hno_horiz r' hr' ⟨Nat.pos_of_ne_zero ha'_pos, hc'0⟩
  · have hm_le : m ≤ D_max := by
      have hc1 : 1 ≤ r'.c := by omega
      nlinarith
    have hx_ub : r'.a * m + r'.x₀ ≤ r'.a * D_max + r'.x₀ := by
      have := Nat.mul_le_mul_left r'.a hm_le; omega
    have hle := hrmaxX_ge r' hr'
    dsimp [X_bnd] at hx_ge; omega

private theorem no_diagonal_ray_in_closed {rays : List AffineRay}
    (hclosed : ∀ r ∈ rays, ∀ n : ℕ, ∃ r' ∈ rays, ∃ m : ℕ,
      evenNext (r.eval n) = some (r'.eval m)) :
    ∀ r ∈ rays, ¬ (0 < r.a ∧ r.c = 2 * r.a) := by
  intro r hr ⟨ha_pos, hc_eq⟩
  have hno_vert := no_vertical_ray_in_closed hclosed
  obtain ⟨rmaxC, _, hrmaxC_ge⟩ :=
    exists_max_nat_on_list rays (by intro hemp; rw [hemp] at hr; cases hr)
      (fun q => q.c + q.d₀ + 1)
  set C_max := rmaxC.c + rmaxC.d₀ + 1
  set k := 20 * (r.a + r.x₀ + r.d₀ + C_max) + 30
  have hk_def : k = 20 * (r.a + r.x₀ + r.d₀ + C_max) + 30 := rfl
  clear_value k
  set n := 3 ^ k
  have hn_def : n = 3 ^ k := rfl
  have hk_ge10 : 10 ≤ k := by omega
  have hsq : k * k < n := by rw [hn_def]; exact sq_lt_pow3_dc hk_ge10
  have hpow_lin : 2 * k + 1 ≤ n := by rw [hn_def]; exact two_mul_add_one_le_pow3_dc k
  have hn_pos : 1 ≤ n := by rw [hn_def]; exact Nat.pos_of_ne_zero (pow_ne_zero k (by decide))
  clear_value n
  obtain ⟨r', hr', m, hm⟩ := hclosed r hr n
  set xn := r.a * n + r.x₀
  set dn := r.c * n + r.d₀
  set x' := r'.a * m + r'.x₀
  set d' := r'.c * m + r'.d₀
  have hm' : evenNext (.D xn dn) = some (.D x' d') := hm
  have hdn_eq : dn = 2 * (r.a * n) + r.d₀ := by dsimp [dn]; rw [hc_eq]; ring
  have hxn_pos : xn ≠ 0 := by
    dsimp [xn]; nlinarith
  -- Extract raw `drainBEven` call on `.D xn dn` (not shortcut since `xn > 0`):
  dsimp [evenNext] at hm'
  simp only [hxn_pos, false_and, ↓reduceIte] at hm'
  have hexists_diag :
      ∃ α β δ : ℕ,
        1 ≤ β ∧ 2 * (r.a * n) ≤ β + 1 ∧ β ≤ 2 * (r.a * n) + 2 * r.x₀ + r.d₀ + 3 ∧
        α ≤ 2 * r.x₀ + r.d₀ + 5 ∧ α % 2 = β % 2 ∧
        drainBEven α β δ = some (.D x' d') := by
    split_ifs at hm' with h1 h2 h3
    · exact ⟨2 * xn - dn - 5, dn + 3, 5, by omega, by omega, by omega, by omega, by omega, hm'⟩
    · exact ⟨dn + 4 - 2 * xn, 2 * xn - 1, 3, by omega, by omega, by omega, by omega, by omega, hm'⟩
    · exact ⟨2 * xn - dn - 2, dn + 2, 2, by omega, by omega, by omega, by omega, by omega, hm'⟩
    · exact ⟨dn + 1 - 2 * xn, 2 * xn + 1, 0, by omega, by omega, by omega, by omega, by omega, hm'⟩
  obtain ⟨α, β, δ, _, hβ_lb, hβ_ub, hα_ub, hpar_ab, hdr⟩ := hexists_diag
  -- Universal lower bound `d' ≥ 3 * β ≥ 6 * n - 3`:
  have hd'_lb : 6 * n - 3 ≤ d' := by
    dsimp [drainBEven] at hdr
    rcases hdr_raw : drainB α β δ with _ | ⟨a_out, d_out⟩
    · rw [hdr_raw] at hdr; cases hdr
    · rw [hdr_raw] at hdr
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hdr
      have h3b := drainB_d_ge_three_mul β α δ a_out d_out hdr_raw
      have h1 : n ≤ r.a * n := by nlinarith
      omega
  -- Show `r'.a ≥ 1` (since vertical and point rays are impossible):
  have ha'_pos : 1 ≤ r'.a := by
    rcases eq_or_ne r'.a 0 with ha'0 | ha'ne
    · rcases eq_or_ne r'.c 0 with hc'0 | hc'ne
      · have hd'_eq : d' = r'.d₀ := by dsimp [d']; rw [hc'0, Nat.zero_mul, Nat.zero_add]
        have hle := hrmaxC_ge r' hr'
        have : C_max < n := by nlinarith
        omega
      · exact absurd ⟨ha'0, Nat.pos_of_ne_zero hc'ne⟩ (hno_vert r' hr')
    · omega
  -- On any ray with `r'.a ≥ 1`, `d' ≤ C_max * (x' + 1)`:
  have hd'_ub : d' ≤ C_max * (x' + 1) := by
    have hle := hrmaxC_ge r' hr'
    have hm_le_x' : m ≤ x' := by dsimp [x']; nlinarith
    have hcm : r'.c * m ≤ r'.c * x' := Nat.mul_le_mul_left r'.c hm_le_x'
    dsimp [d']
    nlinarith
  -- Split on whether `drainB α β δ` underflows or not:
  by_cases hno : minA β ≤ α
  · -- Zero-underflow case: `2 * x' ≤ α + roundsL β ≤ α + 2 * k`, contradicting `6 * n - 3 ≤ d' ≤ C_max * (x' + 1)`
    dsimp [drainBEven] at hdr
    obtain ⟨hdr_eq, hnn_da, _⟩ := drainB_eq_of_ge_minA β α δ hno
    rw [hdr_eq] at hdr
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hdr
    have hβ_pow : 2 * β ≤ 3 ^ (2 * k) := by
      have h1 : 2 * β ≤ (2 * k + 1) * n := by
        have h4a : 4 * r.a ≤ 2 * k := by omega
        have hk_le_sq : k ≤ k * k := Nat.le_mul_self k
        have hrem : 4 * r.x₀ + 2 * r.d₀ + 6 ≤ n := by omega
        have h4an : 4 * r.a * n ≤ 2 * k * n := Nat.mul_le_mul_right n h4a
        have h4eq : 4 * (r.a * n) = 4 * r.a * n := by ring
        have hmul_eq : (2 * k + 1) * n = 2 * k * n + n := by ring
        omega
      have h2 : (2 * k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hpow_lin
      have h3 : n * n = 3 ^ (2 * k) := by rw [hn_def, ← Nat.pow_add]; ring_nf
      omega
    have hrl := (theta_and_roundsL_le_of_pow3 (2 * k) β hβ_pow).2
    have hrel := two_deltaA_add_theta_eq β
    have hx'_ub : 2 * x' ≤ α + 2 * k := by
      have hda_le : deltaA β ≤ (roundsL β : ℤ) := by omega
      have hpar_da := deltaA_parity β
      generalize deltaA β = da at hdr hnn_da hda_le hpar_da
      omega
    have hprod_lt : C_max * (x' + 1) < k * k := by
      have h1 : 20 * C_max ≤ k := by omega
      have h2 : x' + 1 ≤ 2 * k := by omega
      have hmul := Nat.mul_le_mul h1 h2
      have heq1 : 20 * C_max * (x' + 1) = 20 * (C_max * (x' + 1)) := by ring
      have heq2 : k * (2 * k) = 2 * (k * k) := by ring
      omega
    omega
  · -- Underflow case: `3 ^ (2 * x' + 2) + 3 ≤ 2 * d'` (`drainB_underflow_exp_bound`),
    -- contradicting `d' ≤ C_max * (x' + 1)` and `6 * n - 3 ≤ d'`!
    dsimp [drainBEven] at hdr
    rcases hdr_raw : drainB α β δ with _ | ⟨a_out, d_out⟩
    · rw [hdr_raw] at hdr; cases hdr
    · rw [hdr_raw] at hdr
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hdr
      have ha_ev := drainB_even β α δ a_out d_out hpar_ab hdr_raw
      have ha_eq : a_out = 2 * x' := by omega
      rw [ha_eq] at hdr_raw
      have hexp := drainB_underflow_exp_bound (by omega : α < minA β) hdr_raw
      by_cases hx_small : x' ≤ C_max
      · have hd_small : d' ≤ C_max * (C_max + 1) := by
          have := Nat.mul_le_mul_left C_max (by omega : x' + 1 ≤ C_max + 1)
          omega
        have hcc : C_max * (C_max + 1) < k * k := by
          have h1 : C_max + 1 ≤ k := by omega
          have h2 : C_max < k := by omega
          have hmul : C_max * (C_max + 1) ≤ C_max * k := Nat.mul_le_mul_left _ h1
          have hmul2 : C_max * k < k * k := Nat.mul_lt_mul_of_pos_right h2 (by omega)
          omega
        omega
      · have h2x : 2 * C_max * (x' + 1) ≤ 2 * x' * (x' + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2d_ub : 2 * d' ≤ 2 * C_max * (x' + 1) := by
          have := Nat.mul_le_mul_left 2 hd'_ub
          have heq : 2 * (C_max * (x' + 1)) = 2 * C_max * (x' + 1) := by ring
          omega
        have hpow_gt := two_mul_succ_lt_pow3_even x'
        omega

/-- Every oblique ray (`a > 0, c > 0, c ≠ 2 * a`) in a closed finite ray list maps projectively
onto another oblique ray in the list along `SlopeGen.cas` or `SlopeGen.turn`. -/
private theorem oblique_ray_projective_step {rays : List AffineRay}
    (hclosed : ∀ r ∈ rays, ∀ n : ℕ, ∃ r' ∈ rays, ∃ m : ℕ,
      evenNext (r.eval n) = some (r'.eval m))
    (r : AffineRay) (hr : r ∈ rays) (ha_pos : 0 < r.a) (hc_pos : 0 < r.c) (hne : r.c ≠ 2 * r.a) :
    ∃ r' ∈ rays,
      (0 < r'.a ∧ 0 < r'.c ∧ r'.c ≠ 2 * r'.a) ∧
      let g := if r.c < 2 * r.a then SlopeGen.cas else SlopeGen.turn
      (slopeApply [g] (2 * (r.a : ℤ)) (r.c : ℤ)).1 * (r'.c : ℤ) =
        (slopeApply [g] (2 * (r.a : ℤ)) (r.c : ℤ)).2 * (2 * (r'.a : ℤ)) := by
  have hno_horiz := no_horizontal_ray_in_closed hclosed
  have hno_vert := no_vertical_ray_in_closed hclosed
  have hno_diag := no_diagonal_ray_in_closed hclosed
  obtain ⟨rmaxP, _, hrmaxP_ge⟩ :=
    exists_max_nat_on_list rays (by intro hemp; rw [hemp] at hr; cases hr)
      (fun q => q.a + q.c + q.x₀ + q.d₀)
  set P := rmaxP.a + rmaxP.c + rmaxP.x₀ + rmaxP.d₀
  set k := 40 * P + 30
  have hk_def : k = 40 * P + 30 := rfl
  clear_value k
  set n := 2 * 3 ^ k
  have hn_def : n = 2 * 3 ^ k := rfl
  have hk_ge30 : 30 ≤ k := by omega
  have hpow_lin := two_mul_add_one_le_pow3_dc k
  have hsq := sq_lt_pow3_dc (by omega : 10 ≤ k)
  have hn_ge_sq : 2 * (k * k) < n := by rw [hn_def]; omega
  clear_value n
  obtain ⟨r', hr', m, hm⟩ := hclosed r hr n
  have hr_leP : r.a + r.c + r.x₀ + r.d₀ ≤ P := hrmaxP_ge r hr
  have hr'_leP : r'.a + r'.c + r'.x₀ + r'.d₀ ≤ P := hrmaxP_ge r' hr'
  have hk_lin_both :
      20 * (r.a + r.c + r.x₀ + r.d₀ + r'.a + r'.c + r'.x₀ + r'.d₀) + 30 ≤ k := by
    omega
  -- `r'` cannot be a point ray (`r'.a = 0 ∧ r'.c = 0`) because mass strictly increases:
  have hr'_nondeg : 0 < r'.a ∨ 0 < r'.c := by
    by_contra hpt
    push Not at hpt
    have ha'0 : r'.a = 0 := by omega
    have hc'0 : r'.c = 0 := by omega
    have hmono := evenNext_mass_strict_mono hm
    dsimp [AffineRay.eval, evenMass] at hmono
    rw [ha'0, hc'0] at hmono
    have hP_lt_n : 4 * P + 10 < n := by nlinarith
    nlinarith
  have hr'_oblique : 0 < r'.a ∧ 0 < r'.c ∧ r'.c ≠ 2 * r'.a := by
    rcases eq_or_ne r'.a 0 with ha'0 | ha'ne
    · exfalso; exact hno_vert r' hr' ⟨ha'0, by omega⟩
    · rcases eq_or_ne r'.c 0 with hc'0 | hc'ne
      · exfalso; exact hno_horiz r' hr' ⟨Nat.pos_of_ne_zero ha'ne, hc'0⟩
      · refine ⟨Nat.pos_of_ne_zero ha'ne, Nat.pos_of_ne_zero hc'ne, ?_⟩
        intro hdiag
        exact hno_diag r' hr' ⟨Nat.pos_of_ne_zero ha'ne, hdiag⟩
  refine ⟨r', hr', hr'_oblique, ?_⟩
  set xn := r.a * n + r.x₀
  set dn := r.c * n + r.d₀
  have hxn_pos : xn ≠ 0 := by dsimp [xn]; nlinarith
  have hm_eq : evenNext (.D xn dn) = some (.D (r'.a * m + r'.x₀) (r'.c * m + r'.d₀)) := hm
  have hk_le_sq : k ≤ k * k := Nat.le_mul_self k
  by_cases hcas_cone : r.c < 2 * r.a
  · -- Cascade cone `r.c < 2 * r.a`:
    simp only [hcas_cone, ↓reduceIte, slopeApply_cons_cas, slopeApply_nil]
    have hcas_ge : casOffset dn + 2 * k ≤ 2 * xn := by
      have hco := casOffset_bounds dn
      have hcn : (r.c + 1) * n ≤ 2 * r.a * n := Nat.mul_le_mul_right n (by omega)
      have hcn_eq : (r.c + 1) * n = r.c * n + n := by ring
      have hxn_eq : 2 * xn = 2 * r.a * n + 2 * r.x₀ := by dsimp [xn]; ring
      have hdn_eq : dn = r.c * n + r.d₀ := rfl
      have hP_le : r.d₀ + 5 + 2 * k ≤ n := by omega
      omega
    have hcas : casOffset dn ≤ 2 * xn := by omega
    rw [evenNext_cascade_eq_drainBEven hcas] at hm_eq
    set α := 2 * xn - casOffset dn
    set β := casBeta dn
    set δ := casDeltaInit dn
    have hco := casOffset_bounds dn
    have hbe := casBeta_bounds dn
    have hpar_ab : α % 2 = β % 2 := by
      have := casOffset_even dn; have := casBeta_even dn; dsimp [α, β]; omega
    have hβ_le : 2 * β ≤ 3 ^ (2 * k) := by
      have h1 : 2 * (r.c * (2 * 3 ^ k) + r.d₀ + 3) ≤ (2 * k + 1) * 3 ^ k := by
        have h4c : 4 * r.c ≤ 2 * k := by omega
        have hd_pow : 2 * r.d₀ + 6 ≤ 3 ^ k := by omega
        have h4cm : 4 * r.c * 3 ^ k ≤ 2 * k * 3 ^ k := Nat.mul_le_mul_right _ h4c
        have heq1 : 2 * (r.c * (2 * 3 ^ k) + r.d₀ + 3) = 4 * r.c * 3 ^ k + (2 * r.d₀ + 6) := by ring
        have heq2 : (2 * k + 1) * 3 ^ k = 2 * k * 3 ^ k + 3 ^ k := by ring
        omega
      have h2 : (2 * k + 1) * 3 ^ k ≤ 3 ^ k * 3 ^ k := Nat.mul_le_mul_right _ hpow_lin
      have h3 : 3 ^ k * 3 ^ k = 3 ^ (2 * k) := by rw [← Nat.pow_add]; ring_nf
      have hβ_ub : β ≤ r.c * n + r.d₀ + 3 := by dsimp [β, dn] at hbe ⊢; omega
      rw [hn_def] at hβ_ub
      omega
    have hpow_α : 2 * β ≤ 3 ^ (α + 1) :=
      le_trans hβ_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmin : minA β ≤ α := minA_le_of_parity_pow3 β α hpar_ab hpow_α
    dsimp [drainBEven] at hm_eq
    obtain ⟨hdr_eq, hnn_da, _⟩ := drainB_eq_of_ge_minA β α δ hmin
    rw [hdr_eq] at hm_eq
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hm_eq
    obtain ⟨hx_m, hd_m⟩ := hm_eq
    have hth_rl := theta_and_roundsL_le_of_pow3 (2 * k) β hβ_le
    have hrel := two_deltaA_add_theta_eq β
    have hpar_out : ((α : ℤ) + deltaA β).toNat % 2 = 0 := by
      have := deltaA_parity β; omega
    have h2xm : 2 * (r'.a * m + r'.x₀) = ((α : ℤ) + deltaA β).toNat := by omega
    have htoNat_eq : (((α : ℤ) + deltaA β).toNat : ℤ) = (α : ℤ) + deltaA β := by omega
    have hd_out : r'.c * m + r'.d₀ = 3 * β + theta β + δ := by
      unfold psi at hd_m; exact hd_m.symm
    have hδ_le : δ ≤ 5 := by dsimp [δ, casDeltaInit]; split_ifs <;> omega
    set e_off : ℕ := casOffset dn - dn
    set eβ : ℕ := β - dn
    have he_off_le : e_off ≤ 5 := by dsimp [e_off]; omega
    have heβ_le : eβ ≤ 3 := by dsimp [eβ]; omega
    have hα_z : (α : ℤ) = (2 * (xn : ℤ) - (dn : ℤ)) - (e_off : ℤ) := by
      dsimp [α, e_off]; omega
    have hβ_z : (β : ℤ) = (dn : ℤ) + (eβ : ℤ) := by
      dsimp [eβ]; omega
    -- Generalize WellFounded.fix terms before nonlinear integer algebra:
    set th_n : ℕ := theta β
    set rl_n : ℕ := roundsL β
    set da_z : ℤ := deltaA β
    have hth_le8 : th_n ≤ 8 * k := by have := hth_rl.1; omega
    have hrl_le4 : rl_n ≤ 4 * k := by have := hth_rl.2; omega
    have hr_raw : 2 * da_z + (th_n : ℤ) = 2 * (rl_n : ℤ) := hrel
    have h1z : ((r'.c * m + r'.d₀ : ℕ) : ℤ) = 3 * (β : ℤ) + (th_n : ℤ) + (δ : ℤ) := by
      exact_mod_cast hd_out
    have h2z : ((2 * (r'.a * m + r'.x₀) : ℕ) : ℤ) = (α : ℤ) + da_z := by
      rw [h2xm, htoNat_eq]
    clear_value th_n rl_n da_z
    have hcross_lhs :
        2 * (r'.a : ℤ) * ((r'.c * m + r'.d₀ : ℕ) : ℤ) -
          (r'.c : ℤ) * ((2 * (r'.a * m + r'.x₀) : ℕ) : ℤ) =
          2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀ := by push_cast; ring
    have hlhs_eq :
        2 * (r'.a : ℤ) * (3 * (β : ℤ) + (th_n : ℤ) + (δ : ℤ)) -
          (r'.c : ℤ) * ((α : ℤ) + da_z) =
          2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀ := by
      rw [← h1z, ← h2z, hcross_lhs]
    have hlhs2 :
        2 * (2 * (r'.a : ℤ) * (3 * (((r.c * n + r.d₀ : ℕ) : ℤ) + (eβ : ℤ)) + (th_n : ℤ) + (δ : ℤ)) -
          (r'.c : ℤ) * ((2 * ((r.a * n + r.x₀ : ℕ) : ℤ) - ((r.c * n + r.d₀ : ℕ) : ℤ)) - (e_off : ℤ)) -
          (2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀)) - (r'.c : ℤ) * (2 * da_z) = 0 := by
      change
        2 * (2 * (r'.a : ℤ) * (3 * ((dn : ℤ) + (eβ : ℤ)) + (th_n : ℤ) + (δ : ℤ)) -
          (r'.c : ℤ) * ((2 * (xn : ℤ) - (dn : ℤ)) - (e_off : ℤ)) -
          (2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀)) - (r'.c : ℤ) * (2 * da_z) = 0
      rw [← hα_z, ← hβ_z]
      linear_combination 2 * hlhs_eq
    have hzero := oblique_cas_cross_zero r.a r.c r.x₀ r.d₀ r'.a r'.c r'.x₀ r'.d₀
      k n th_n rl_n δ e_off eβ da_z hk_lin_both hn_ge_sq he_off_le heβ_le
      hth_le8 hrl_le4 hδ_le hr_raw hlhs2
    linarith
  · -- Turnaround cone `2 * r.a < r.c`:
    have hturn_strict : 2 * r.a + 1 ≤ r.c := by omega
    simp only [hcas_cone, ↓reduceIte, slopeApply_cons_turn, slopeApply_nil]
    have hturn_lt : 2 * xn + 2 * k + 6 ≤ dn := by
      have han : (2 * r.a + 1) * n ≤ r.c * n := Nat.mul_le_mul_right n hturn_strict
      have han_eq : (2 * r.a + 1) * n = 2 * r.a * n + n := by ring
      have hxn_eq : 2 * xn = 2 * r.a * n + 2 * r.x₀ := by dsimp [xn]; ring
      have hdn_eq : dn = r.c * n + r.d₀ := rfl
      have hP_le : 2 * r.x₀ + 2 * k + 6 ≤ n := by omega
      omega
    dsimp [evenNext] at hm_eq
    simp only [hxn_pos, false_and, show ¬ (2 * xn ≥ dn + 5) by omega,
      show ¬ (2 * xn ≥ dn + 2) by omega, and_false, ↓reduceIte] at hm_eq
    have hexists_turn :
        ∃ α β δ : ℕ,
          (α + 2 * xn = dn + 4 ∨ α + 2 * xn = dn + 1) ∧
          (β + 1 = 2 * xn ∨ β = 2 * xn + 1) ∧
          δ ≤ 3 ∧ α % 2 = β % 2 ∧
          drainBEven α β δ = some (.D (r'.a * m + r'.x₀) (r'.c * m + r'.d₀)) := by
      by_cases hpar : dn % 2 = 1
      · simp only [hpar, ↓reduceIte] at hm_eq
        exact ⟨dn + 4 - 2 * xn, 2 * xn - 1, 3, Or.inl (by omega), Or.inl (by omega),
          by omega, by omega, hm_eq⟩
      · simp only [hpar, ↓reduceIte] at hm_eq
        exact ⟨dn + 1 - 2 * xn, 2 * xn + 1, 0, Or.inr (by omega), Or.inr rfl,
          by omega, by omega, hm_eq⟩
    obtain ⟨α, β, δ, hα_eq, hβ_eq, hδ_le, hpar_ab, hdr⟩ := hexists_turn
    have hα_ge : 2 * k ≤ α := by omega
    have hβ_le : 2 * β ≤ 3 ^ (2 * k) := by
      have h1 : 2 * (2 * (r.a * (2 * 3 ^ k) + r.x₀) + 1) ≤ (2 * k + 1) * 3 ^ k := by
        have hx0_pow : 4 * r.x₀ + 2 ≤ 3 ^ k := by omega
        have h8a : 8 * r.a ≤ 2 * k := by omega
        have h8am : 8 * r.a * 3 ^ k ≤ 2 * k * 3 ^ k := Nat.mul_le_mul_right _ h8a
        have heq1 : 2 * (2 * (r.a * (2 * 3 ^ k) + r.x₀) + 1) = 8 * r.a * 3 ^ k + (4 * r.x₀ + 2) := by ring
        have heq2 : (2 * k + 1) * 3 ^ k = 2 * k * 3 ^ k + 3 ^ k := by ring
        omega
      have h2 : (2 * k + 1) * 3 ^ k ≤ 3 ^ k * 3 ^ k := Nat.mul_le_mul_right _ hpow_lin
      have h3 : 3 ^ k * 3 ^ k = 3 ^ (2 * k) := by rw [← Nat.pow_add]; ring_nf
      have hβ_ub : β ≤ 2 * (r.a * n + r.x₀) + 1 := by dsimp [xn] at hβ_eq ⊢; omega
      rw [hn_def] at hβ_ub
      omega
    have hpow_α : 2 * β ≤ 3 ^ (α + 1) :=
      le_trans hβ_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmin : minA β ≤ α := minA_le_of_parity_pow3 β α hpar_ab hpow_α
    dsimp [drainBEven] at hdr
    obtain ⟨hdr_eq, hnn_da, _⟩ := drainB_eq_of_ge_minA β α δ hmin
    rw [hdr_eq] at hdr
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hdr
    obtain ⟨hx_m, hd_m⟩ := hdr
    have hth_rl := theta_and_roundsL_le_of_pow3 (2 * k) β hβ_le
    have hrel := two_deltaA_add_theta_eq β
    have hpar_out : ((α : ℤ) + deltaA β).toNat % 2 = 0 := by
      have := deltaA_parity β; omega
    have h2xm : 2 * (r'.a * m + r'.x₀) = ((α : ℤ) + deltaA β).toNat := by omega
    have htoNat_eq : (((α : ℤ) + deltaA β).toNat : ℤ) = (α : ℤ) + deltaA β := by omega
    have hd_out : r'.c * m + r'.d₀ = 3 * β + theta β + δ := by
      unfold psi at hd_m; exact hd_m.symm
    set th_n : ℕ := theta β
    set rl_n : ℕ := roundsL β
    set da_z : ℤ := deltaA β
    have hth_le8 : th_n ≤ 8 * k := by have := hth_rl.1; omega
    have hrl_le4 : rl_n ≤ 4 * k := by have := hth_rl.2; omega
    have hr_raw : 2 * da_z + (th_n : ℤ) = 2 * (rl_n : ℤ) := hrel
    have h1z : ((r'.c * m + r'.d₀ : ℕ) : ℤ) = 3 * (β : ℤ) + (th_n : ℤ) + (δ : ℤ) := by
      exact_mod_cast hd_out
    have h2z : ((2 * (r'.a * m + r'.x₀) : ℕ) : ℤ) = (α : ℤ) + da_z := by
      rw [h2xm, htoNat_eq]
    clear_value th_n rl_n da_z
    have hcross_lhs :
        2 * (r'.a : ℤ) * ((r'.c * m + r'.d₀ : ℕ) : ℤ) -
          (r'.c : ℤ) * ((2 * (r'.a * m + r'.x₀) : ℕ) : ℤ) =
          2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀ := by push_cast; ring
    have hlhs_eq :
        2 * (r'.a : ℤ) * (3 * (β : ℤ) + (th_n : ℤ) + (δ : ℤ)) -
          (r'.c : ℤ) * ((α : ℤ) + da_z) =
          2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀ := by
      rw [← h1z, ← h2z, hcross_lhs]
    set eα : ℤ := (α : ℤ) - ((dn : ℤ) - 2 * (xn : ℤ))
    set eβ : ℤ := (β : ℤ) - 2 * (xn : ℤ)
    have heα_b : 1 ≤ eα ∧ eα ≤ 4 := by
      dsimp [eα]
      rcases hα_eq with h | h
      · have hz : (α : ℤ) + 2 * (xn : ℤ) = (dn : ℤ) + 4 := by exact_mod_cast h
        constructor <;> linarith
      · have hz : (α : ℤ) + 2 * (xn : ℤ) = (dn : ℤ) + 1 := by exact_mod_cast h
        constructor <;> linarith
    have heβ_b : -1 ≤ eβ ∧ eβ ≤ 1 := by
      dsimp [eβ]
      rcases hβ_eq with h | h
      · have hz : (β : ℤ) + 1 = 2 * (xn : ℤ) := by exact_mod_cast h
        constructor <;> linarith
      · have hz : (β : ℤ) = 2 * (xn : ℤ) + 1 := by exact_mod_cast h
        constructor <;> linarith
    have hα_rep : (α : ℤ) = ((dn : ℤ) - 2 * (xn : ℤ)) + eα := by dsimp [eα]; ring
    have hβ_rep : (β : ℤ) = 2 * (xn : ℤ) + eβ := by dsimp [eβ]; ring
    have hlhs2 :
        2 * (2 * (r'.a : ℤ) * (3 * (2 * ((r.a * n + r.x₀ : ℕ) : ℤ) + eβ) + (th_n : ℤ) + (δ : ℤ)) -
          (r'.c : ℤ) * ((((r.c * n + r.d₀ : ℕ) : ℤ) - 2 * ((r.a * n + r.x₀ : ℕ) : ℤ)) + eα) -
          (2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀)) - (r'.c : ℤ) * (2 * da_z) = 0 := by
      change
        2 * (2 * (r'.a : ℤ) * (3 * (2 * (xn : ℤ) + eβ) + (th_n : ℤ) + (δ : ℤ)) -
          (r'.c : ℤ) * (((dn : ℤ) - 2 * (xn : ℤ)) + eα) -
          (2 * (r'.a : ℤ) * r'.d₀ - 2 * (r'.c : ℤ) * r'.x₀)) - (r'.c : ℤ) * (2 * da_z) = 0
      rw [← hα_rep, ← hβ_rep]
      linear_combination 2 * hlhs_eq
    have hzero := oblique_turn_cross_zero r.a r.c r.x₀ r.d₀ r'.a r'.c r'.x₀ r'.d₀
      k n th_n rl_n δ eα eβ da_z hk_lin_both hn_ge_sq heα_b heβ_b
      hth_le8 hrl_le4 hδ_le hr_raw hlhs2
    linarith

/-- **Theorem (`THM-NO-FINITE-UNION-AFFINE-RAYS-CLOSED`)**:
No non-empty finite union of 1-parameter affine rays `n ↦ .D (a * n + x₀) (c * n + d₀)`
(including arbitrary finite sets of exception points via `a = c = 0`) is forward-closed under
`evenNext`. Unconditionally rules out the entire finite-union 1-parameter `AffRLE` invariant class
for both Holdout #623 and Sibling Holdout #568. -/
theorem no_finite_union_affine_rays_closed_evenNext (rays : List AffineRay) (hne : rays ≠ []) :
    ∃ r ∈ rays, ∃ n : ℕ, ∀ r' ∈ rays, ∀ m : ℕ,
      evenNext (r.eval n) ≠ some (r'.eval m) := by
  by_contra hnot
  push Not at hnot
  -- Eliminate horizontal, vertical, and diagonal rays:
  have hno_horiz := no_horizontal_ray_in_closed hnot
  have hno_vert := no_vertical_ray_in_closed hnot
  have hno_diag := no_diagonal_ray_in_closed hnot
  -- Show at least one oblique ray exists (cannot consist solely of single points by strict Lyapunov growth):
  let obList : List AffineRay :=
    rays.filter (fun q => decide (0 < q.a ∧ 0 < q.c ∧ q.c ≠ 2 * q.a))
  have hob_ne : obList ≠ [] := by
    intro hemp
    -- Every ray in `rays` must be a point ray (`a = 0 ∧ c = 0`):
    have hall_pt : ∀ q ∈ rays, q.a = 0 ∧ q.c = 0 := by
      intro q hq
      by_contra hne_pt
      have ha_or_c : 0 < q.a ∨ 0 < q.c := by omega
      have hob : 0 < q.a ∧ 0 < q.c ∧ q.c ≠ 2 * q.a := by
        rcases eq_or_ne q.a 0 with ha0 | hane
        · exfalso; exact hno_vert q hq ⟨ha0, by omega⟩
        · rcases eq_or_ne q.c 0 with hc0 | hcne
          · exfalso; exact hno_horiz q hq ⟨Nat.pos_of_ne_zero hane, hc0⟩
          · refine ⟨Nat.pos_of_ne_zero hane, Nat.pos_of_ne_zero hcne, fun hd =>
              hno_diag q hq ⟨Nat.pos_of_ne_zero hane, hd⟩⟩
      have hmem : q ∈ obList := List.mem_filter.mpr ⟨hq, by simp [hob]⟩
      rw [hemp] at hmem; cases hmem
    obtain ⟨rmax, hrmax_in, hrmax_ge⟩ :=
      exists_max_nat_on_list rays hne (fun q => evenMass (q.eval 0))
    obtain ⟨r', hr', m, hm⟩ := hnot rmax hrmax_in 0
    have hmono := evenNext_mass_strict_mono hm
    have hr'_pt := hall_pt r' hr'
    have heq0 : r'.eval m = r'.eval 0 := by
      dsimp [AffineRay.eval]; rw [hr'_pt.1, hr'_pt.2]; simp
    rw [heq0] at hmono
    have hle := hrmax_ge r' hr'
    omega
  -- Build a total directed slope transition map `nxt : Fin N → Fin N` on `obList`:
  set N := obList.length
  have hN_pos : 0 < N := List.length_pos_iff.mpr hob_ne
  let getRay : Fin N → AffineRay := fun i => obList[i.1]'i.2
  have hget_mem : ∀ i : Fin N, getRay i ∈ rays := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.2)).1
  have hget_ob : ∀ i : Fin N,
      0 < (getRay i).a ∧ 0 < (getRay i).c ∧ (getRay i).c ≠ 2 * (getRay i).a := fun i => by
    simpa using (List.mem_filter.mp (List.getElem_mem i.2)).2
  let genOf : Fin N → SlopeGen := fun i =>
    if (getRay i).c < 2 * (getRay i).a then SlopeGen.cas else SlopeGen.turn
  have hstep_exists : ∀ i : Fin N, ∃ j : Fin N,
      (slopeApply [genOf i] (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ)).1 * ((getRay j).c : ℤ) =
        (slopeApply [genOf i] (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ)).2 *
          (2 * ((getRay j).a : ℤ)) := by
    intro i
    obtain ⟨ha, hc, hne_ac⟩ := hget_ob i
    obtain ⟨r', hr', hr'_ob, hpar⟩ :=
      oblique_ray_projective_step hnot (getRay i) (hget_mem i) ha hc hne_ac
    have hr'_in : r' ∈ obList := List.mem_filter.mpr ⟨hr', by simp [hr'_ob]⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hr'_in
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    simpa [getRay, genOf, hidx_eq] using hpar
  choose nxt hnxt using hstep_exists
  -- Extract a directed cycle `i₀ → nxt i₀ → ... → nxt^[L] i₀ = i₀` (`L ≥ 1`):
  obtain ⟨i₀, L, hL_pos, hcyc⟩ := exists_cycle_fin hN_pos nxt
  -- Build the word `w` along the cycle of length `L` and verify `ValidSlopeOrbit` + parallel return:
  have hwalk : ∀ (t : ℕ) (i : Fin N),
      ∃ w : List SlopeGen,
        w.length = t ∧
        ValidSlopeOrbit w (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ) ∧
        (slopeApply w (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ)).1 *
            ((getRay (nxt^[t] i)).c : ℤ) =
          (slopeApply w (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ)).2 *
            (2 * ((getRay (nxt^[t] i)).a : ℤ)) := by
    intro t
    induction t with
    | zero =>
      intro i
      obtain ⟨ha, hc, _⟩ := hget_ob i
      refine ⟨[], rfl, ⟨by omega, by omega⟩, ?_⟩
      simp [slopeApply_nil]; ring
    | succ t ih =>
      intro i
      obtain ⟨w, hlen, hv_next, hpar_next⟩ := ih (nxt i)
      obtain ⟨ha_i, hc_i, hne_i⟩ := hget_ob i
      obtain ⟨ha_n, hc_n, _⟩ := hget_ob (nxt i)
      have hpar_step := hnxt i
      set g := genOf i
      set u1 : ℤ := (slopeApply [g] (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ)).1
      set d1 : ℤ := (slopeApply [g] (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ)).2
      set un : ℤ := 2 * ((getRay (nxt i)).a : ℤ)
      set dn : ℤ := ((getRay (nxt i)).c : ℤ)
      have hu1_pos : 0 < u1 := by
        dsimp [u1, g, genOf]; split_ifs <;> simp [slopeApply_cons_cas, slopeApply_cons_turn, slopeApply_nil] <;> omega
      have hd1_pos : 0 < d1 := by
        dsimp [d1, g, genOf]; split_ifs <;> simp [slopeApply_cons_cas, slopeApply_cons_turn, slopeApply_nil] <;> omega
      have hun_pos : 0 < un := by dsimp [un]; omega
      have hdn_pos : 0 < dn := by dsimp [dn]; omega
      -- Scale `(u1, d1)` and `(un, dn)` by positive integers `dn` and `d1` so they become equal:
      have hvec_eq : (dn * u1, dn * d1) = (d1 * un, d1 * dn) := by
        ext
        · dsimp [u1, d1, un, dn] at hpar_step ⊢; linarith
        · ring
      -- Transfer `ValidSlopeOrbit w` from `(un, dn)` to `(u1, d1)`:
      have hv_u1 : ValidSlopeOrbit w u1 d1 := by
        rw [← validSlopeOrbit_scale w hdn_pos]
        have h1 : ValidSlopeOrbit w (d1 * un) (d1 * dn) := (validSlopeOrbit_scale w hd1_pos).mpr hv_next
        have hfst : dn * u1 = d1 * un := congrArg Prod.fst hvec_eq
        have hsnd : dn * d1 = d1 * dn := congrArg Prod.snd hvec_eq
        rwa [hfst, hsnd]
      -- Combine `[g]` and `w` into `g :: w`:
      refine ⟨g :: w, by simp [hlen], ?_, ?_⟩
      · dsimp [g, genOf] at hv_u1 ⊢
        split_ifs with hlt
        · refine ⟨by omega, by omega, ?_⟩
          simpa [u1, d1, g, genOf, hlt, slopeApply_cons_cas, slopeApply_nil] using hv_u1
        · refine ⟨by omega, by omega, ?_⟩
          simpa [u1, d1, g, genOf, hlt, slopeApply_cons_turn, slopeApply_nil] using hv_u1
      · have hcomp : slopeApply (g :: w) (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ) =
            slopeApply w u1 d1 := by
          have := slopeApply_append [g] w (2 * ((getRay i).a : ℤ)) ((getRay i).c : ℤ)
          simpa [u1, d1] using this
        rw [hcomp, Function.iterate_succ_apply]
        -- Scale both sides by `dn > 0`:
        have hscale1 := slopeApply_scale w dn u1 d1
        have hscale2 := slopeApply_scale w d1 un dn
        have hfst : dn * u1 = d1 * un := congrArg Prod.fst hvec_eq
        have hsnd : dn * d1 = d1 * dn := congrArg Prod.snd hvec_eq
        rw [hfst, hsnd] at hscale1
        have heq_scaled :
            (dn * (slopeApply w u1 d1).1, dn * (slopeApply w u1 d1).2) =
              (d1 * (slopeApply w un dn).1, d1 * (slopeApply w un dn).2) := by
          rw [← hscale1, hscale2]
        have h1_sc : dn * (slopeApply w u1 d1).1 = d1 * (slopeApply w un dn).1 :=
          congrArg Prod.fst heq_scaled
        have h2_sc : dn * (slopeApply w u1 d1).2 = d1 * (slopeApply w un dn).2 :=
          congrArg Prod.snd heq_scaled
        set cF : ℤ := ((getRay (nxt^[t] (nxt i))).c : ℤ)
        set aF : ℤ := 2 * ((getRay (nxt^[t] (nxt i))).a : ℤ)
        have hmul : dn * ((slopeApply w u1 d1).1 * cF - (slopeApply w u1 d1).2 * aF) = 0 := by
          calc dn * ((slopeApply w u1 d1).1 * cF - (slopeApply w u1 d1).2 * aF)
              = (dn * (slopeApply w u1 d1).1) * cF - (dn * (slopeApply w u1 d1).2) * aF := by ring
            _ = d1 * ((slopeApply w un dn).1 * cF - (slopeApply w un dn).2 * aF) := by
                rw [h1_sc, h2_sc]; ring
            _ = 0 := by
                have : (slopeApply w un dn).1 * cF - (slopeApply w un dn).2 * aF = 0 := by
                  dsimp [un, dn, cF, aF]; linarith [hpar_next]
                rw [this, mul_zero]
        rcases mul_eq_zero.mp hmul with hdn0 | hdiff0
        · omega
        · linarith
  obtain ⟨w, hlen, hv_cyc, hpar_cyc⟩ := hwalk L i₀
  rw [hcyc] at hpar_cyc
  have hw_ne : w ≠ [] := by intro hw; subst hw; simp at hlen; omega
  exact slopeSemigroup_no_parallel_vector w hw_ne hv_cyc hpar_cyc

/-! ## 4. Unconditional 2-Parameter Diagonal-Straddling Affine Lattice Cone Obstruction -/

/-- A 2-parameter affine lattice cone `(m, n) ↦ .D (a₁ * m + a₂ * n + x₀) (c₁ * m + c₂ * n + d₀)`. -/
structure AffineCone2D where
  a₁ : ℕ
  a₂ : ℕ
  c₁ : ℕ
  c₂ : ℕ
  x₀ : ℕ
  d₀ : ℕ
  deriving DecidableEq, Repr

/-- Evaluation of a 2-parameter affine lattice cone at `(m, n) : ℕ × ℕ`. -/
def AffineCone2D.eval (C : AffineCone2D) (m n : ℕ) : EvenState :=
  .D (C.a₁ * m + C.a₂ * n + C.x₀) (C.c₁ * m + C.c₂ * n + C.d₀)

/-- From `evenNext (.D x d) = none`, derive the explicit linear-vs-exponential corridor bound
showing `|2 * x - d|` is asymptotically `O(log_3 x)` (specifically strictly smaller than any
prescribed fraction of `x` once `x` is sufficiently large). -/
private theorem halt1_linear_gap_bound {x d K : ℕ}
    (hK : 10 ≤ K)
    (hnone : evenNext (.D x d) = none) :
    (2 * x ≤ d + K + 5 ∨ 7 * K * (2 * x - d - 5) ≤ 2 * d + 5) ∧
    (d ≤ 2 * x + K + 1 ∨ 7 * K * (d + 1 - 2 * x) ≤ 4 * x + 1) := by
  have hhl : highLevelNext (.D (2 * x) d) = none := by
    have hsim := evenNext_commutes (.D x d)
    unfold evenToHigh at hsim
    rw [hnone] at hsim
    simpa using hsim.symm
  obtain ⟨_, hcor⟩ := highLevelNext_eq_none_corridor (a := 2 * x) (d := d) (by omega) hhl
  rcases hcor with ⟨hgt, h2 | hexp⟩ | ⟨hle, hexp⟩
  · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · refine ⟨?_, Or.inl (by omega)⟩
    by_cases hgap : 2 * x - d - 5 ≤ K
    · exact Or.inl (by omega)
    · right
      set g := 2 * x - d - 5
      have hsq := sq_lt_pow3_dc (by omega : 10 ≤ g)
      have hKg : K * g ≤ g * g := Nat.mul_le_mul_right g (by omega)
      nlinarith
  · refine ⟨Or.inl (by omega), ?_⟩
    by_cases hgap : d + 1 - 2 * x ≤ K
    · exact Or.inl (by omega)
    · right
      set g := d + 1 - 2 * x
      have hsq := sq_lt_pow3_dc (by omega : 10 ≤ g)
      have hKg : K * g ≤ g * g := Nat.mul_le_mul_right g (by omega)
      nlinarith

/-- **Theorem (`THM-AFFINE-CONE-2D-STRADDLING-HALTS`)**:
Every 2-parameter affine lattice cone `C` whose interior straddles the diagonal `d = 2 * x`
(`C.c₁ < 2 * C.a₁` and `2 * C.a₂ < C.c₂`) contains unboundedly many 1-step halting states
(`evenNext (C.eval m n) = none`). Consequently, no diagonal-straddling 2D affine lattice cone
can serve as a non-halting invariant for Holdout #623 or Sibling Holdout #568. -/
theorem affineCone_straddling_contains_unbounded_halt1 (C : AffineCone2D)
    (hlo : C.c₁ < 2 * C.a₁) (hhi : 2 * C.a₂ < C.c₂) (B : ℕ) :
    ∃ m n : ℕ, B ≤ C.a₁ * m + C.a₂ * n + C.x₀ ∧
      B ≤ C.c₁ * m + C.c₂ * n + C.d₀ ∧
      evenNext (C.eval m n) = none := by
  have hdet_lt : C.a₂ * C.c₁ < C.a₁ * C.c₂ := by nlinarith
  set Δ : ℕ := C.a₁ * C.c₂ - C.a₂ * C.c₁
  have hΔ_pos : 1 ≤ Δ := by omega
  set K : ℕ := 10 * (C.a₁ + C.a₂ + C.c₁ + C.c₂ + 10)
  have hK10 : 10 ≤ K := by dsimp [K]; omega
  have hK_a1 : 10 * C.a₁ ≤ K := by dsimp [K]; omega
  have hK_a2 : 10 * C.a₂ ≤ K := by dsimp [K]; omega
  set S : ℕ := C.a₁ + C.a₂ + C.c₁ + C.c₂ + C.x₀ + C.d₀ + K + 10
  have hS_bounds :
      C.a₁ ≤ S ∧ C.a₂ ≤ S ∧ C.c₁ ≤ S ∧ C.c₂ ≤ S ∧ C.x₀ ≤ S ∧ C.d₀ ≤ S ∧ K + 5 ≤ S ∧ 10 ≤ S := by
    dsimp [S]; omega
  clear_value K S
  set N : ℕ := B + 10 * (S * S)
  have hN_def : N = B + 10 * (S * S) := rfl
  clear_value N
  obtain ⟨x, d, hx_ge, hd_ge, hx_mod, hd_mod, hnone⟩ :=
    halt1_dense_mod2D hΔ_pos C.x₀ C.d₀ N
  have hgap := halt1_linear_gap_bound hK10 hnone
  have hS_sq_le_x : 10 * (S * S) ≤ x := by omega
  have hS_sq_le_d : 10 * (S * S) ≤ d := by omega
  have hB_le_x : B ≤ x := by omega
  have hB_le_d : B ≤ d := by omega
  have hS_le_sq : S ≤ S * S := Nat.le_mul_self S
  have h100_le_sq : 100 ≤ S * S := by nlinarith
  have hx0_le : C.x₀ ≤ x := by omega
  have hd0_le : C.d₀ ≤ d := by omega
  have hd_le_3x : d ≤ 3 * x := by
    rcases hgap.2 with h2a | h2b
    · omega
    · have : 70 * (d + 1 - 2 * x) ≤ 4 * x + 1 := by
        have h1 : 7 * 10 * (d + 1 - 2 * x) ≤ 7 * K * (d + 1 - 2 * x) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hK10)
        omega
      omega
  -- Show both Cramer numerators are non-negative:
  have hnum_m_pos : C.a₂ * (d - C.d₀) ≤ C.c₂ * (x - C.x₀) := by
    have hcx0 : C.c₂ * C.x₀ ≤ S * S := Nat.mul_le_mul hS_bounds.2.2.2.1 hS_bounds.2.2.2.2.1
    have ha2K : C.a₂ * (K + 1) ≤ S * S := Nat.mul_le_mul hS_bounds.2.1 (by omega)
    have ha2_d_gap : C.a₂ * (d - 2 * x) ≤ x / 2 + C.a₂ * (K + 1) := by
      rcases hgap.2 with h1 | h2
      · have : d - 2 * x ≤ K + 1 := by omega
        have := Nat.mul_le_mul_left C.a₂ this; omega
      · have hmul : 70 * (C.a₂ * (d - 2 * x)) ≤ 4 * x + 1 := by
          have h1 : 7 * (10 * C.a₂) * (d - 2 * x) ≤ 7 * K * (d + 1 - 2 * x) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 7 hK_a2) (by omega)
          have h2' : 70 * (C.a₂ * (d - 2 * x)) = 7 * (10 * C.a₂) * (d - 2 * x) := by ring
          omega
        omega
    have h1 : C.a₂ * (d - C.d₀) ≤ C.a₂ * d := Nat.mul_le_mul_left C.a₂ (Nat.sub_le d C.d₀)
    have h2 : C.a₂ * d ≤ 2 * C.a₂ * x + C.a₂ * (d - 2 * x) := by
      have hle : C.a₂ * d ≤ C.a₂ * (2 * x + (d - 2 * x)) := Nat.mul_le_mul_left C.a₂ (by omega)
      have heq : C.a₂ * (2 * x + (d - 2 * x)) = 2 * C.a₂ * x + C.a₂ * (d - 2 * x) := by ring
      omega
    have h3 : C.c₂ * (x - C.x₀) = C.c₂ * x - C.c₂ * C.x₀ := Nat.mul_sub_left_distrib C.c₂ x C.x₀
    have h4 : (2 * C.a₂ + 1) * x ≤ C.c₂ * x := Nat.mul_le_mul_right x (by omega)
    have h4' : 2 * C.a₂ * x + x ≤ C.c₂ * x := by linarith
    omega
  have hnum_n_pos : C.c₁ * (x - C.x₀) ≤ C.a₁ * (d - C.d₀) := by
    have ha1d0 : C.a₁ * C.d₀ ≤ S * S := Nat.mul_le_mul hS_bounds.1 hS_bounds.2.2.2.2.2.1
    have ha1K : C.a₁ * (K + 5) ≤ S * S := Nat.mul_le_mul hS_bounds.1 hS_bounds.2.2.2.2.2.2.1
    have ha1_2x_gap : C.a₁ * (2 * x - d) ≤ x / 2 + C.a₁ * (K + 5) := by
      rcases hgap.1 with h1 | h2
      · have : 2 * x - d ≤ K + 5 := by omega
        have := Nat.mul_le_mul_left C.a₁ this; omega
      · have hmul : 70 * (C.a₁ * (2 * x - d - 5)) ≤ 2 * d + 5 := by
          have h1 : 7 * (10 * C.a₁) * (2 * x - d - 5) ≤ 7 * K * (2 * x - d - 5) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hK_a1)
          have h2' : 70 * (C.a₁ * (2 * x - d - 5)) = 7 * (10 * C.a₁) * (2 * x - d - 5) := by ring
          omega
        have hsplit : C.a₁ * (2 * x - d) ≤ C.a₁ * (2 * x - d - 5) + C.a₁ * 5 := by
          have : 2 * x - d ≤ (2 * x - d - 5) + 5 := by omega
          calc C.a₁ * (2 * x - d) ≤ C.a₁ * ((2 * x - d - 5) + 5) := Nat.mul_le_mul_left _ this
            _ = C.a₁ * (2 * x - d - 5) + C.a₁ * 5 := by ring
        have h5_le : C.a₁ * 5 ≤ C.a₁ * (K + 5) := Nat.mul_le_mul_left _ (by omega)
        omega
    have h1 : C.c₁ * (x - C.x₀) ≤ C.c₁ * x := Nat.mul_le_mul_left C.c₁ (Nat.sub_le x C.x₀)
    have h2 : C.c₁ * x + x ≤ 2 * C.a₁ * x := by
      have : (C.c₁ + 1) * x ≤ 2 * C.a₁ * x := Nat.mul_le_mul_right x (by omega)
      linarith
    have h3 : 2 * C.a₁ * x ≤ C.a₁ * d + C.a₁ * (2 * x - d) := by
      have hle : C.a₁ * (2 * x) ≤ C.a₁ * (d + (2 * x - d)) := Nat.mul_le_mul_left C.a₁ (by omega)
      have heq1 : 2 * C.a₁ * x = C.a₁ * (2 * x) := by ring
      have heq2 : C.a₁ * (d + (2 * x - d)) = C.a₁ * d + C.a₁ * (2 * x - d) := by ring
      omega
    have h4 : C.a₁ * (d - C.d₀) = C.a₁ * d - C.a₁ * C.d₀ := Nat.mul_sub_left_distrib C.a₁ d C.d₀
    omega
  -- Divisibility of `x - x₀` and `d - d₀` by `Δ` gives exact integer coordinates `(m, n)`:
  have hdvd_x : Δ ∣ (x - C.x₀) := by
    have hx_eq := (Nat.div_add_mod x Δ).symm
    have hx0_eq := (Nat.div_add_mod C.x₀ Δ).symm
    have hq_le : C.x₀ / Δ ≤ x / Δ := by
      by_contra hgt
      have h1 : x / Δ + 1 ≤ C.x₀ / Δ := by omega
      have h2 := Nat.mul_le_mul_left Δ h1
      have h3 : Δ * (x / Δ + 1) = Δ * (x / Δ) + Δ := by ring
      have hlt : x % Δ < Δ := Nat.mod_lt x hΔ_pos
      omega
    refine ⟨x / Δ - C.x₀ / Δ, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hmul_le := Nat.mul_le_mul_left Δ hq_le
    omega
  have hdvd_d : Δ ∣ (d - C.d₀) := by
    have hd_eq := (Nat.div_add_mod d Δ).symm
    have hd0_eq := (Nat.div_add_mod C.d₀ Δ).symm
    have hq_le : C.d₀ / Δ ≤ d / Δ := by
      by_contra hgt
      have h1 : d / Δ + 1 ≤ C.d₀ / Δ := by omega
      have h2 := Nat.mul_le_mul_left Δ h1
      have h3 : Δ * (d / Δ + 1) = Δ * (d / Δ) + Δ := by ring
      have hlt : d % Δ < Δ := Nat.mod_lt d hΔ_pos
      omega
    refine ⟨d / Δ - C.d₀ / Δ, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hmul_le := Nat.mul_le_mul_left Δ hq_le
    omega
  obtain ⟨kx, hkx⟩ := hdvd_x
  obtain ⟨kd, hkd⟩ := hdvd_d
  set m : ℕ := C.c₂ * kx - C.a₂ * kd
  set n : ℕ := C.a₁ * kd - C.c₁ * kx
  have hm_le : C.a₂ * kd ≤ C.c₂ * kx := by
    have : Δ * (C.a₂ * kd) ≤ Δ * (C.c₂ * kx) := by
      calc Δ * (C.a₂ * kd) = C.a₂ * (Δ * kd) := by ring
        _ = C.a₂ * (d - C.d₀) := by rw [← hkd]
        _ ≤ C.c₂ * (x - C.x₀) := hnum_m_pos
        _ = C.c₂ * (Δ * kx) := by rw [hkx]
        _ = Δ * (C.c₂ * kx) := by ring
    exact Nat.le_of_mul_le_mul_left this hΔ_pos
  have hn_le : C.c₁ * kx ≤ C.a₁ * kd := by
    have : Δ * (C.c₁ * kx) ≤ Δ * (C.a₁ * kd) := by
      calc Δ * (C.c₁ * kx) = C.c₁ * (Δ * kx) := by ring
        _ = C.c₁ * (x - C.x₀) := by rw [← hkx]
        _ ≤ C.a₁ * (d - C.d₀) := hnum_n_pos
        _ = C.a₁ * (Δ * kd) := by rw [hkd]
        _ = Δ * (C.a₁ * kd) := by ring
    exact Nat.le_of_mul_le_mul_left this hΔ_pos
  have hx_eval : C.a₁ * m + C.a₂ * n + C.x₀ = x := by
    have hz : ((C.a₁ * m + C.a₂ * n + C.x₀ : ℕ) : ℤ) = (x : ℤ) := by
      have hm_z : (m : ℤ) = (C.c₂ : ℤ) * kx - (C.a₂ : ℤ) * kd := by dsimp [m]; omega
      have hn_z : (n : ℤ) = (C.a₁ : ℤ) * kd - (C.c₁ : ℤ) * kx := by dsimp [n]; omega
      have hΔ_z : (Δ : ℤ) = (C.a₁ : ℤ) * C.c₂ - (C.a₂ : ℤ) * C.c₁ := by dsimp [Δ]; omega
      have hkx_z : (x : ℤ) - C.x₀ = (Δ : ℤ) * kx := by omega
      push_cast
      rw [hm_z, hn_z]
      calc (C.a₁ : ℤ) * ((C.c₂ : ℤ) * kx - (C.a₂ : ℤ) * kd) +
              (C.a₂ : ℤ) * ((C.a₁ : ℤ) * kd - (C.c₁ : ℤ) * kx) + C.x₀
          = ((C.a₁ : ℤ) * C.c₂ - (C.a₂ : ℤ) * C.c₁) * kx + C.x₀ := by ring
        _ = (Δ : ℤ) * kx + C.x₀ := by rw [← hΔ_z]
        _ = (x : ℤ) := by linarith
    exact_mod_cast hz
  have hd_eval : C.c₁ * m + C.c₂ * n + C.d₀ = d := by
    have hz : ((C.c₁ * m + C.c₂ * n + C.d₀ : ℕ) : ℤ) = (d : ℤ) := by
      have hm_z : (m : ℤ) = (C.c₂ : ℤ) * kx - (C.a₂ : ℤ) * kd := by dsimp [m]; omega
      have hn_z : (n : ℤ) = (C.a₁ : ℤ) * kd - (C.c₁ : ℤ) * kx := by dsimp [n]; omega
      have hΔ_z : (Δ : ℤ) = (C.a₁ : ℤ) * C.c₂ - (C.a₂ : ℤ) * C.c₁ := by dsimp [Δ]; omega
      have hkd_z : (d : ℤ) - C.d₀ = (Δ : ℤ) * kd := by omega
      push_cast
      rw [hm_z, hn_z]
      calc (C.c₁ : ℤ) * ((C.c₂ : ℤ) * kx - (C.a₂ : ℤ) * kd) +
              (C.c₂ : ℤ) * ((C.a₁ : ℤ) * kd - (C.c₁ : ℤ) * kx) + C.d₀
          = ((C.a₁ : ℤ) * C.c₂ - (C.a₂ : ℤ) * C.c₁) * kd + C.d₀ := by ring
        _ = (Δ : ℤ) * kd + C.d₀ := by rw [← hΔ_z]
        _ = (d : ℤ) := by linarith
    exact_mod_cast hz
  refine ⟨m, n, by omega, by omega, ?_⟩
  dsimp [AffineCone2D.eval]
  rw [hx_eval, hd_eval]
  exact hnone

end Holdout623
