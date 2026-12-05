import Holdout623.Underflow

/-!
# Exact Era-Return Map, Mass-Shear Coordinates & Ternary-Möbius vs Gauss Dynamics

This module derives the exact multi-step **Era-Return Map** (`eraNext`) of BB(6) Holdout #623 from
the skew-linear single-layer transducer decomposition, introduces the unconventional **Mass-Shear
Coordinates** `(M, d) = (4 * x + d, d)`, and rigorously resolves the apparent relationship between
#623's projective dynamics and classical Gauss continued fractions:

1. **Mass-Shear Coordinate Diagonalization (`evenNext_*_mass_law`, `evenNext_*_projective_bound`)**:
   Under `(M, d) = (4 * x + d, d)`, #623 does *not* perform additive Euclidean subtraction:
   - **Zero-Underflow Cascades** act diagonally (`M' = M + 4 + 2 * L`, `d' = 3 * d + c + theta`),
     leaving `M` nearly constant while tripling `d`, with exact cross-multiplied projective error
     `|(d' : ℤ) * M - 3 * d * M'| ≤ (14 + 4 * m) * M`.
   - **Zero-Underflow Turnarounds** act by the $\mathrm{PGL}_2(\mathbb{Z})$ shear
     `(2 * M', 2 * d') = (M + 3 * d + c_M + 4 * L, 3 * (M - d) + c_d + 2 * theta)`, with exact
     cross-multiplied projective error against `3 * (M - d) / (M + 3 * d)` bounded by `O(m * M)`.
2. **Exact Multi-Step Era-Return Acceleration (`cascadeRun`, `eraNext`, `is_valid_era_acceleration`)**:
   - Every Cascade step strictly decreases `x` (`evenNext_cascade_x_lt`, valid even with harmless
     underflows), yielding a fuel-free well-founded multi-step cascade map `cascadeRun` and exact
     Poincaré turnaround return map `eraNext : EvenState → Option EvenState`.
   - `is_valid_era_acceleration` proves `IsValidAcceleration target evenStart evenEncode eraNext`,
     giving `IsDoesNotHalt target ↔ ¬ CollatzHalts eraNext evenStart`.
   - In the zero-underflow regime, `r`-step cascades obey exact `x`-shift covariance driven by the
     autonomous 1-variable tripling map `tauCas`, and every era strictly flips turnaround `d`-parity
     (`eraNext_turnaround_parity_flip` : `d' % 2 = 1 - d % 2`).
3. **Exact Ternary-Möbius vs Gauss Continued-Fraction Theory**:
   - Defines the 2-branch ternary-Möbius projective map `ternaryMobius`
     (`F(w) = 3 * w` for `w < 1/3`, `F(w) = 3 * (1 - w) / (1 + 3 * w)` for `w ≥ 1/3`) and its exact
     inverse branches `invCas` and `invTurn`.
   - **Why #623 matches the Gauss histogram (`ternaryMobius_perron_frobenius_gauss`,
     `ternaryMobius_preserves_gauss_ratio`)**: the classical Gauss density `ρ(w) = 1 / (1 + w)` is
     an *exact* fixed point of `F`'s Perron–Frobenius transfer operator, and `F⁻¹([a, b])`
     multiplicatively preserves the Gauss log-measure ratio `(1 + b) / (1 + a)` on every interval.
   - **Why #623's Era-Return Map is NOT the Gauss continued-fraction map
     (`eraBranch_endpoints`, `eraBranch_uniform_expansion`, `eraCylinder_gaussRatio_excess`)**:
     every `r`-cascade era branch `T_r(y) = 3 ^ r * (3 * (1 - y) / (1 + 3 * y))` maps `(y_r, y_{r+1}]`
     onto `[1/3, 1)` with uniform hyperbolic expansion `≥ 4 / 3 > 1`, and its Gauss cylinder ratio
     equals `1 + 4 * 3 ^ r / (3 ^ (r + 1) + 1) ^ 2` (telescoping to `3 / 2`), decaying
     *exponentially* (`Θ(3⁻ʳ)`) rather than polynomially (`Θ(k⁻²)`).
-/

namespace Holdout623

open BusyBeaver
open BusyBeaver.Excursion
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-! ## 1. Unconventional Mass-Shear Coordinates `(M, d) = (4 * x + d, d)` -/

/-- Coordinate map `(x, d) ↦ (M, d) = (4 * x + d, d)`. -/
def toMassCoords : EvenState → ℕ × ℕ
  | .D x d => (4 * x + d, d)

/-- Inverse coordinate map `(M, d) ↦ .D ((M - d) / 4) d` on `d ≤ M ∧ (M - d) % 4 = 0`. -/
def fromMassCoords (M d : ℕ) : EvenState :=
  .D ((M - d) / 4) d

@[simp] theorem fromMassCoords_toMassCoords (s : EvenState) :
    fromMassCoords (toMassCoords s).1 (toMassCoords s).2 = s := by
  rcases s with ⟨x, d⟩
  dsimp [toMassCoords, fromMassCoords]
  congr 1
  omega

theorem toMassCoords_fromMassCoords {M d : ℕ} (hle : d ≤ M) (hmod : (M - d) % 4 = 0) :
    toMassCoords (fromMassCoords M d) = (M, d) := by
  dsimp [toMassCoords, fromMassCoords]
  ext <;> omega

/-- Boolean predicate identifying the Cascade cone (`d` odd with `2x ≥ d + 5`, or `d` even with
`2x ≥ d + 2`). Its negation is the Turnaround cone. -/
def IsCascadeState : EvenState → Bool
  | .D x d =>
    (decide (d % 2 = 1) && decide (2 * x ≥ d + 5)) ||
    (decide (d % 2 = 0) && decide (2 * x ≥ d + 2))

/-- Autonomous 1-variable zero-underflow cascade recurrence `d ↦ d'`. -/
def tauCas (d : ℕ) : ℕ :=
  if d % 2 = 1 then psi (d + 3) + 5 else psi (d + 2) + 2

theorem tauCas_parity (d : ℕ) : tauCas d % 2 = d % 2 := by
  unfold tauCas
  split_ifs with hd
  · have hp := psi_parity (d + 3); omega
  · have hp := psi_parity (d + 2); omega

/-- **Exact Even-Cascade Law in `(M, d)` Coordinates**:
`M` drifts logarithmically by `4 + 2 * roundsL (d + 2)` while `d` triples to `3 * d + 8 + theta (d + 2)`. -/
theorem evenNext_even_cascade_mass_law {x d : ℕ}
    (hd : d % 2 = 0) (hcas : 2 * x ≥ d + 2) (hno : minA (d + 2) ≤ 2 * x - d - 2) :
    ∃ x' : ℕ,
      evenNext (.D x d) = some (.D x' (psi (d + 2) + 2)) ∧
      evenMass (.D x' (psi (d + 2) + 2)) = evenMass (.D x d) + 4 + 2 * roundsL (d + 2) ∧
      psi (d + 2) + 2 = 3 * d + 8 + theta (d + 2) := by
  obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (d + 2) (2 * x - d - 2) 2 hno
  set a' := (((2 * x - d - 2 : ℕ) : ℤ) + deltaA (d + 2)).toNat
  have ha'_even : a' % 2 = 0 := by
    have hp := deltaA_parity (d + 2)
    omega
  refine ⟨a' / 2, ?_, ?_, by unfold psi; omega⟩
  · dsimp [evenNext, drainBEven]
    split_ifs <;> try omega
    rw [hdr]; rfl
  · dsimp [evenMass]
    omega

/-- **Exact Odd-Cascade Law in `(M, d)` Coordinates**:
`M` drifts logarithmically by `4 + 2 * roundsL (d + 3)` while `d` triples to `3 * d + 14 + theta (d + 3)`. -/
theorem evenNext_odd_cascade_mass_law {x d : ℕ}
    (hd : d % 2 = 1) (hcas : 2 * x ≥ d + 5) (hno : minA (d + 3) ≤ 2 * x - d - 5) :
    ∃ x' : ℕ,
      evenNext (.D x d) = some (.D x' (psi (d + 3) + 5)) ∧
      evenMass (.D x' (psi (d + 3) + 5)) = evenMass (.D x d) + 4 + 2 * roundsL (d + 3) ∧
      psi (d + 3) + 5 = 3 * d + 14 + theta (d + 3) := by
  obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (d + 3) (2 * x - d - 5) 5 hno
  set a' := (((2 * x - d - 5 : ℕ) : ℤ) + deltaA (d + 3)).toNat
  have ha'_even : a' % 2 = 0 := by
    have hp := deltaA_parity (d + 3)
    omega
  refine ⟨a' / 2, ?_, ?_, by unfold psi; omega⟩
  · dsimp [evenNext, drainBEven]
    split_ifs <;> try omega
    rw [hdr]; rfl
  · dsimp [evenMass]
    omega

/-- **Exact Even-Turnaround Law in `(M, d)` Coordinates**:
`(2 * M', 2 * d') = (M + 3 * d + 10 + 4 * L, 3 * (M - d) + 6 + 2 * theta)`. -/
theorem evenNext_even_turnaround_mass_law {x d : ℕ}
    (hd : d % 2 = 0) (hturn : 2 * x ≤ d) (hno : minA (2 * x + 1) ≤ d + 1 - 2 * x) :
    ∃ x' : ℕ,
      evenNext (.D x d) = some (.D x' (psi (2 * x + 1))) ∧
      2 * evenMass (.D x' (psi (2 * x + 1))) =
        evenMass (.D x d) + 3 * d + 10 + 4 * roundsL (2 * x + 1) ∧
      2 * psi (2 * x + 1) = 3 * (evenMass (.D x d) - d) + 6 + 2 * theta (2 * x + 1) := by
  obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (2 * x + 1) (d + 1 - 2 * x) 0 hno
  set a' := (((d + 1 - 2 * x : ℕ) : ℤ) + deltaA (2 * x + 1)).toNat
  have ha'_even : a' % 2 = 0 := by
    have hp := deltaA_parity (2 * x + 1)
    omega
  refine ⟨a' / 2, ?_, ?_, ?_⟩
  · dsimp [evenNext, drainBEven]
    split_ifs <;> try omega
    rw [hdr]; simp
  · dsimp [evenMass]; omega
  · dsimp [evenMass]; unfold psi; omega

/-- **Exact Odd-Turnaround Law in `(M, d)` Coordinates**:
`(2 * M', 2 * d') = (M + 3 * d + 16 + 4 * L, 3 * (M - d) + 2 * theta)`. -/
theorem evenNext_odd_turnaround_mass_law {x d : ℕ}
    (hd : d % 2 = 1) (hx1 : 1 ≤ x) (hturn : 2 * x ≤ d + 3)
    (hno : minA (2 * x - 1) ≤ d + 4 - 2 * x) :
    ∃ x' : ℕ,
      evenNext (.D x d) = some (.D x' (psi (2 * x - 1) + 3)) ∧
      2 * evenMass (.D x' (psi (2 * x - 1) + 3)) =
        evenMass (.D x d) + 3 * d + 16 + 4 * roundsL (2 * x - 1) ∧
      2 * (psi (2 * x - 1) + 3) = 3 * (evenMass (.D x d) - d) + 2 * theta (2 * x - 1) := by
  obtain ⟨hdr, hnn, hmass⟩ := drainB_eq_of_ge_minA (2 * x - 1) (d + 4 - 2 * x) 3 hno
  set a' := (((d + 4 - 2 * x : ℕ) : ℤ) + deltaA (2 * x - 1)).toNat
  have ha'_even : a' % 2 = 0 := by
    have hp := deltaA_parity (2 * x - 1)
    omega
  refine ⟨a' / 2, ?_, ?_, ?_⟩
  · dsimp [evenNext, drainBEven]
    split_ifs <;> try omega
    rw [hdr]; rfl
  · dsimp [evenMass]; omega
  · dsimp [evenMass]; unfold psi; omega

/-- **Theorem (`THM-CASCADE-PROJECTIVE-APPROX`)**:
On any zero-underflow Cascade step `.D x d → .D x' d'` with `2 * (d + 3) ≤ 3 ^ m`, the quadratic
main terms cancel identically upon cross-multiplying `d' / M'` against `3 * d / M`, leaving an
exact logarithmic remainder bounded by `(14 + 4 * m) * M`. -/
theorem evenNext_cascade_projective_bound {x d x' d' m : ℕ}
    (hcas : IsCascadeState (.D x d) = true)
    (hno : NoUnderflowAt (.D x d))
    (hpow : 2 * (d + 3) ≤ 3 ^ m)
    (hstep : evenNext (.D x d) = some (.D x' d')) :
    let M : ℤ := evenMass (.D x d);
    let M' : ℤ := evenMass (.D x' d');
    -(14 + 4 * (m : ℤ)) * M ≤ (d' : ℤ) * M - 3 * (d : ℤ) * M' ∧
    (d' : ℤ) * M - 3 * (d : ℤ) * M' ≤ (14 + 4 * (m : ℤ)) * M := by
  dsimp only
  dsimp [IsCascadeState] at hcas
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · have hx2 : 2 * x ≥ d + 2 := by simp [hd0] at hcas; omega
    have hno' : minA (d + 2) ≤ 2 * x - d - 2 := by
      unfold NoUnderflowAt at hno; dsimp only at hno; split_ifs at hno <;> omega
    obtain ⟨x₁, hs₁, hm₁, hd₁⟩ := evenNext_even_cascade_mass_law hd0 hx2 hno'
    rw [hstep] at hs₁
    cases hs₁
    obtain ⟨hth, hL⟩ := theta_and_roundsL_le_of_pow3 m (d + 2) (by omega)
    have hM_ge : 3 * d + 4 ≤ evenMass (.D x d) := by dsimp [evenMass]; omega
    have hident : ((psi (d + 2) + 2 : ℕ) : ℤ) * (evenMass (.D x d) : ℤ) -
        3 * (d : ℤ) * (evenMass (.D x' (psi (d + 2) + 2)) : ℤ) =
        (8 + (theta (d + 2) : ℤ)) * (evenMass (.D x d) : ℤ) -
        3 * (d : ℤ) * (4 + 2 * (roundsL (d + 2) : ℤ)) := by
      rw [hm₁, hd₁]; push_cast; ring
    rw [hident]
    have hM_nn : (0 : ℤ) ≤ (evenMass (.D x d) : ℤ) := Nat.cast_nonneg _
    have h1 : 3 * (d : ℤ) * (4 + 2 * (roundsL (d + 2) : ℤ)) ≤
        (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ)) := by
      have ha : 3 * (d : ℤ) ≤ (evenMass (.D x d) : ℤ) := by omega
      have hb : 4 + 2 * (roundsL (d + 2) : ℤ) ≤ 4 + 2 * (m : ℤ) := by omega
      calc 3 * (d : ℤ) * (4 + 2 * (roundsL (d + 2) : ℤ))
          ≤ (evenMass (.D x d) : ℤ) * (4 + 2 * (roundsL (d + 2) : ℤ)) :=
            mul_le_mul_of_nonneg_right ha (by omega)
        _ ≤ (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ)) :=
            mul_le_mul_of_nonneg_left hb hM_nn
    have h2 : (8 + (theta (d + 2) : ℤ)) * (evenMass (.D x d) : ℤ) ≤
        (14 + 4 * (m : ℤ)) * (evenMass (.D x d) : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hM_nn
    have h3 : (0 : ℤ) ≤ 3 * (d : ℤ) * (4 + 2 * (roundsL (d + 2) : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have h4 : (0 : ℤ) ≤ (8 + (theta (d + 2) : ℤ)) * (evenMass (.D x d) : ℤ) :=
      mul_nonneg (by omega) hM_nn
    have h5 : (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ)) ≤
        (14 + 4 * (m : ℤ)) * (evenMass (.D x d) : ℤ) := by
      have : 4 + 2 * (m : ℤ) ≤ 14 + 4 * (m : ℤ) := by omega
      calc (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ))
          = (4 + 2 * (m : ℤ)) * (evenMass (.D x d) : ℤ) := by ring
        _ ≤ (14 + 4 * (m : ℤ)) * (evenMass (.D x d) : ℤ) :=
            mul_le_mul_of_nonneg_right this hM_nn
    constructor <;> linarith
  · have hx5 : 2 * x ≥ d + 5 := by simp [hd1] at hcas; omega
    have hno' : minA (d + 3) ≤ 2 * x - d - 5 := by
      unfold NoUnderflowAt at hno; dsimp only at hno; split_ifs at hno <;> omega
    obtain ⟨x₁, hs₁, hm₁, hd₁⟩ := evenNext_odd_cascade_mass_law hd1 hx5 hno'
    rw [hstep] at hs₁
    cases hs₁
    obtain ⟨hth, hL⟩ := theta_and_roundsL_le_of_pow3 m (d + 3) hpow
    have hM_ge : 3 * d + 10 ≤ evenMass (.D x d) := by dsimp [evenMass]; omega
    have hident : ((psi (d + 3) + 5 : ℕ) : ℤ) * (evenMass (.D x d) : ℤ) -
        3 * (d : ℤ) * (evenMass (.D x' (psi (d + 3) + 5)) : ℤ) =
        (14 + (theta (d + 3) : ℤ)) * (evenMass (.D x d) : ℤ) -
        3 * (d : ℤ) * (4 + 2 * (roundsL (d + 3) : ℤ)) := by
      rw [hm₁, hd₁]; push_cast; ring
    rw [hident]
    have hM_nn : (0 : ℤ) ≤ (evenMass (.D x d) : ℤ) := Nat.cast_nonneg _
    have h1 : 3 * (d : ℤ) * (4 + 2 * (roundsL (d + 3) : ℤ)) ≤
        (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ)) := by
      have ha : 3 * (d : ℤ) ≤ (evenMass (.D x d) : ℤ) := by omega
      have hb : 4 + 2 * (roundsL (d + 3) : ℤ) ≤ 4 + 2 * (m : ℤ) := by omega
      calc 3 * (d : ℤ) * (4 + 2 * (roundsL (d + 3) : ℤ))
          ≤ (evenMass (.D x d) : ℤ) * (4 + 2 * (roundsL (d + 3) : ℤ)) :=
            mul_le_mul_of_nonneg_right ha (by omega)
        _ ≤ (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ)) :=
            mul_le_mul_of_nonneg_left hb hM_nn
    have h2 : (14 + (theta (d + 3) : ℤ)) * (evenMass (.D x d) : ℤ) ≤
        (14 + 4 * (m : ℤ)) * (evenMass (.D x d) : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hM_nn
    have h3 : (0 : ℤ) ≤ 3 * (d : ℤ) * (4 + 2 * (roundsL (d + 3) : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have h4 : (0 : ℤ) ≤ (14 + (theta (d + 3) : ℤ)) * (evenMass (.D x d) : ℤ) :=
      mul_nonneg (by omega) hM_nn
    have h5 : (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ)) ≤
        (14 + 4 * (m : ℤ)) * (evenMass (.D x d) : ℤ) := by
      have : 4 + 2 * (m : ℤ) ≤ 14 + 4 * (m : ℤ) := by omega
      calc (evenMass (.D x d) : ℤ) * (4 + 2 * (m : ℤ))
          = (4 + 2 * (m : ℤ)) * (evenMass (.D x d) : ℤ) := by ring
        _ ≤ (14 + 4 * (m : ℤ)) * (evenMass (.D x d) : ℤ) :=
            mul_le_mul_of_nonneg_right this hM_nn
    constructor <;> linarith

/-- **Theorem (`THM-TURNAROUND-PROJECTIVE-APPROX`)**:
On any zero-underflow Turnaround step `.D x d → .D x' d'` (excluding the `x = 0 ∧ d % 2 = 1`
entry shortcut) with `2 * (2 * x + 1) ≤ 3 ^ m`, cross-multiplying `d' / M'` against the Möbius
turnaround branch `3 * (M - d) / (M + 3 * d)` cancels the quadratic terms identically, leaving an
exact logarithmic remainder bounded by `(24 + 6 * m) * (M + 3 * d)`. -/
theorem evenNext_turnaround_projective_bound {x d x' d' m : ℕ}
    (hturn : IsCascadeState (.D x d) = false)
    (hnot0 : ¬ (x = 0 ∧ d % 2 = 1))
    (hno : NoUnderflowAt (.D x d))
    (hpow : 2 * (2 * x + 1) ≤ 3 ^ m)
    (hstep : evenNext (.D x d) = some (.D x' d')) :
    let M : ℤ := evenMass (.D x d);
    let M' : ℤ := evenMass (.D x' d');
    -(24 + 6 * (m : ℤ)) * (M + 3 * (d : ℤ)) ≤
      (d' : ℤ) * (M + 3 * (d : ℤ)) - 3 * (M - (d : ℤ)) * M' ∧
    (d' : ℤ) * (M + 3 * (d : ℤ)) - 3 * (M - (d : ℤ)) * M' ≤
      (3 + 4 * (m : ℤ)) * (M + 3 * (d : ℤ)) := by
  dsimp only
  dsimp [IsCascadeState] at hturn
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · have hx_le : 2 * x ≤ d := by simp [hd0] at hturn; omega
    have hno' : minA (2 * x + 1) ≤ d + 1 - 2 * x := by
      unfold NoUnderflowAt at hno; dsimp only at hno; split_ifs at hno <;> omega
    obtain ⟨x₁, hs₁, hm₁, hd₁⟩ := evenNext_even_turnaround_mass_law hd0 hx_le hno'
    rw [hstep] at hs₁
    cases hs₁
    obtain ⟨hth, hL⟩ := theta_and_roundsL_le_of_pow3 m (2 * x + 1) hpow
    set S : ℤ := (evenMass (.D x d) : ℤ) + 3 * (d : ℤ)
    set D : ℤ := (evenMass (.D x d) : ℤ) - (d : ℤ)
    have hDS : 0 ≤ D ∧ D ≤ S ∧ 0 ≤ S := by dsimp [D, S, evenMass]; omega
    have h2ident : 2 * (((psi (2 * x + 1) : ℕ) : ℤ) * S -
        3 * D * (evenMass (.D x' (psi (2 * x + 1))) : ℤ)) =
        (6 + 2 * (theta (2 * x + 1) : ℤ)) * S -
        3 * D * (10 + 4 * (roundsL (2 * x + 1) : ℤ)) := by
      have hmZ : 2 * (evenMass (.D x' (psi (2 * x + 1))) : ℤ) =
          S + 10 + 4 * (roundsL (2 * x + 1) : ℤ) := by
        dsimp [S]; exact_mod_cast hm₁
      have hdZ : 2 * ((psi (2 * x + 1) : ℕ) : ℤ) =
          3 * D + 6 + 2 * (theta (2 * x + 1) : ℤ) := by
        dsimp [D, evenMass] at hd₁ ⊢; omega
      calc 2 * (((psi (2 * x + 1) : ℕ) : ℤ) * S -
              3 * D * (evenMass (.D x' (psi (2 * x + 1))) : ℤ))
          = (2 * ((psi (2 * x + 1) : ℕ) : ℤ)) * S -
              3 * D * (2 * (evenMass (.D x' (psi (2 * x + 1))) : ℤ)) := by ring
        _ = (6 + 2 * (theta (2 * x + 1) : ℤ)) * S -
              3 * D * (10 + 4 * (roundsL (2 * x + 1) : ℤ)) := by
              rw [hmZ, hdZ]; ring
    have hup : (6 + 2 * (theta (2 * x + 1) : ℤ)) * S ≤ (6 + 8 * (m : ℤ)) * S :=
      mul_le_mul_of_nonneg_right (by omega) hDS.2.2
    have hdn : 3 * D * (10 + 4 * (roundsL (2 * x + 1) : ℤ)) ≤ (48 + 12 * (m : ℤ)) * S := by
      calc 3 * D * (10 + 4 * (roundsL (2 * x + 1) : ℤ))
          ≤ 3 * S * (10 + 4 * (roundsL (2 * x + 1) : ℤ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by omega)
        _ = (30 + 12 * (roundsL (2 * x + 1) : ℤ)) * S := by ring
        _ ≤ (48 + 12 * (m : ℤ)) * S :=
            mul_le_mul_of_nonneg_right (by omega) hDS.2.2
    have hnn1 : 0 ≤ 3 * D * (10 + 4 * (roundsL (2 * x + 1) : ℤ)) :=
      mul_nonneg (by linarith) (by omega)
    have hnn2 : 0 ≤ (6 + 2 * (theta (2 * x + 1) : ℤ)) * S :=
      mul_nonneg (by omega) hDS.2.2
    constructor <;> linarith
  · have hx1 : 1 ≤ x := by omega
    have hx_le : 2 * x ≤ d + 3 := by simp [hd1] at hturn; omega
    have hno' : minA (2 * x - 1) ≤ d + 4 - 2 * x := by
      unfold NoUnderflowAt at hno; dsimp only at hno; split_ifs at hno <;> omega
    obtain ⟨x₁, hs₁, hm₁, hd₁⟩ := evenNext_odd_turnaround_mass_law hd1 hx1 hx_le hno'
    rw [hstep] at hs₁
    cases hs₁
    obtain ⟨hth, hL⟩ := theta_and_roundsL_le_of_pow3 m (2 * x - 1) (by omega)
    set S : ℤ := (evenMass (.D x d) : ℤ) + 3 * (d : ℤ)
    set D : ℤ := (evenMass (.D x d) : ℤ) - (d : ℤ)
    have hDS : 0 ≤ D ∧ D ≤ S ∧ 0 ≤ S := by dsimp [D, S, evenMass]; omega
    have h2ident : 2 * (((psi (2 * x - 1) + 3 : ℕ) : ℤ) * S -
        3 * D * (evenMass (.D x' (psi (2 * x - 1) + 3)) : ℤ)) =
        2 * (theta (2 * x - 1) : ℤ) * S -
        3 * D * (16 + 4 * (roundsL (2 * x - 1) : ℤ)) := by
      have hmZ : 2 * (evenMass (.D x' (psi (2 * x - 1) + 3)) : ℤ) =
          S + 16 + 4 * (roundsL (2 * x - 1) : ℤ) := by
        dsimp [S]; exact_mod_cast hm₁
      have hdZ : 2 * ((psi (2 * x - 1) + 3 : ℕ) : ℤ) =
          3 * D + 2 * (theta (2 * x - 1) : ℤ) := by
        dsimp [D, evenMass] at hd₁ ⊢; omega
      calc 2 * (((psi (2 * x - 1) + 3 : ℕ) : ℤ) * S -
              3 * D * (evenMass (.D x' (psi (2 * x - 1) + 3)) : ℤ))
          = (2 * ((psi (2 * x - 1) + 3 : ℕ) : ℤ)) * S -
              3 * D * (2 * (evenMass (.D x' (psi (2 * x - 1) + 3)) : ℤ)) := by ring
        _ = 2 * (theta (2 * x - 1) : ℤ) * S -
              3 * D * (16 + 4 * (roundsL (2 * x - 1) : ℤ)) := by
              rw [hmZ, hdZ]; ring
    have hup : 2 * (theta (2 * x - 1) : ℤ) * S ≤ (6 + 8 * (m : ℤ)) * S :=
      mul_le_mul_of_nonneg_right (by omega) hDS.2.2
    have hdn : 3 * D * (16 + 4 * (roundsL (2 * x - 1) : ℤ)) ≤ (48 + 12 * (m : ℤ)) * S := by
      calc 3 * D * (16 + 4 * (roundsL (2 * x - 1) : ℤ))
          ≤ 3 * S * (16 + 4 * (roundsL (2 * x - 1) : ℤ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by omega)
        _ = (48 + 12 * (roundsL (2 * x - 1) : ℤ)) * S := by ring
        _ ≤ (48 + 12 * (m : ℤ)) * S :=
            mul_le_mul_of_nonneg_right (by omega) hDS.2.2
    have hnn1 : 0 ≤ 3 * D * (16 + 4 * (roundsL (2 * x - 1) : ℤ)) :=
      mul_nonneg (by linarith) (by omega)
    have hnn2 : 0 ≤ 2 * (theta (2 * x - 1) : ℤ) * S :=
      mul_nonneg (by omega) hDS.2.2
    constructor <;> linarith

/-! ## 2. Exact Multi-Step Cascade & Era-Return Acceleration (`cascadeRun`, `eraNext`) -/

/-- `x`-projection on `EvenState` used as the exact well-founded termination measure for cascades. -/
def evenX : EvenState → ℕ
  | .D x _ => x

/-- **Lemma (`LEM-CASCADE-STRICT-X-DESCENT`)**:
Every Cascade transition `.D x d → .D x' d'` (including any harmless underflows) strictly decreases
`x` (`x' < x`), guaranteeing finite termination of every cascade run without auxiliary fuel. -/
theorem evenNext_cascade_x_lt {s s' : EvenState}
    (hcas : IsCascadeState s = true) (hstep : evenNext s = some s') :
    evenX s' < evenX s := by
  rcases s with ⟨x, d⟩
  rcases s' with ⟨x', d'⟩
  dsimp [evenX]
  dsimp [IsCascadeState] at hcas
  dsimp [evenNext, drainBEven] at hstep
  split_ifs at hstep with h1 h2 h3 h4
  · simp [h1.1, h1.2] at hcas
  · rcases hdr : drainB (2 * x - d - 5) (d + 3) 5 with _ | ⟨a', d''⟩
    · rw [hdr] at hstep; cases hstep
    · rw [hdr] at hstep
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
      have hlt := drainB_a_lt_add_b (d + 3) (2 * x - d - 5) 5 a' d'' (by omega) hdr
      omega
  · simp [h3] at hcas
    omega
  · rcases hdr : drainB (2 * x - d - 2) (d + 2) 2 with _ | ⟨a', d''⟩
    · rw [hdr] at hstep; cases hstep
    · rw [hdr] at hstep
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
      have hlt := drainB_a_lt_add_b (d + 2) (2 * x - d - 2) 2 a' d'' (by omega) hdr
      omega
  · have hd0 : d % 2 = 0 := by omega
    simp [hd0] at hcas
    omega

/-- Exact maximal cascade evaluation: iterates `evenNext` from `s` until reaching the Turnaround
region (`IsCascadeState = false`) or halting (`none`). -/
def cascadeRun (s : EvenState) : Option EvenState :=
  if hc : IsCascadeState s = true then
    match hn : evenNext s with
    | none => none
    | some s' =>
      have : evenX s' < evenX s := evenNext_cascade_x_lt hc hn
      cascadeRun s'
  else
    some s
termination_by evenX s

/-- Exact **Era-Return Map** on `EvenState`: executes one `evenNext` transition (a turnaround when
`s` is in the turnaround region) followed by the complete maximal cascade `cascadeRun`. -/
def eraNext (s : EvenState) : Option EvenState :=
  match evenNext s with
  | none => none
  | some s₁ => cascadeRun s₁

theorem cascadeRun_spec (s : EvenState) :
    match cascadeRun s with
    | none => CollatzHalts evenNext s
    | some s_end => CollatzReachesStar evenNext s s_end ∧ IsCascadeState s_end = false := by
  induction hx : evenX s using Nat.strong_induction_on generalizing s with
  | h k ih =>
    subst hx
    rw [cascadeRun]
    by_cases hc : IsCascadeState s = true
    · simp only [hc, ↓reduceDIte]
      rcases hn : evenNext s with _ | s'
      · exact CollatzHalts.of_next_eq_none hn
      · simp only
        have hlt := evenNext_cascade_x_lt hc hn
        have hrec := ih (evenX s') hlt s' rfl
        rcases hcr : cascadeRun s' with _ | s_end
        · rw [hcr] at hrec
          exact CollatzHalts.of_next_eq_some hn hrec
        · rw [hcr] at hrec
          exact ⟨CollatzReachesStar.head hn hrec.1, hrec.2⟩
    · simp only [hc]
      exact ⟨CollatzReachesStar.refl evenNext s, Bool.eq_false_iff.mpr hc⟩

theorem eraNext_lands_in_turnaround {s s' : EvenState} (h : eraNext s = some s') :
    IsCascadeState s' = false := by
  unfold eraNext at h
  rcases hn : evenNext s with _ | s₁
  · rw [hn] at h; cases h
  · rw [hn] at h
    dsimp only at h
    have hspec := cascadeRun_spec s₁
    rw [h] at hspec
    exact hspec.2

/-- **Theorem (`THM-ERA-RETURN-ACCELERATION`)**:
`eraNext` is a kernel-verified Collatz-like Poincaré acceleration of Holdout #623: every step
executes a turnaround + maximal cascade era, preserving both `IsHalt` and `IsDoesNotHalt`. -/
theorem is_valid_era_acceleration :
    IsValidAcceleration target evenStart evenEncode eraNext := by
  refine is_valid_even_acceleration.of_collatz (embed := id)
    (CollatzReachesStar.refl evenNext evenStart) ?_
  intro s
  unfold eraNext
  rcases hn : evenNext s with _ | s₁
  · simp only [Option.map_none]
    exact CollatzStepsTo.of_eq hn
  · simp only
    have hspec := cascadeRun_spec s₁
    rcases hcr : cascadeRun s₁ with _ | s_end
    · rw [hcr] at hspec
      simp only [Option.map_none]
      exact CollatzStepsTo.head hn hspec
    · rw [hcr] at hspec
      simp only [Option.map_some, id_eq]
      exact CollatzReachesPlus.head hn hspec.1

theorem isHalt_iff_era_acceleration :
    IsHalt target ↔ CollatzHalts eraNext evenStart :=
  IsValidAcceleration.isHalt_iff_constructive is_valid_era_acceleration

theorem isDoesNotHalt_iff_era_acceleration :
    IsDoesNotHalt target ↔ ¬ CollatzHalts eraNext evenStart :=
  IsValidAcceleration.isDoesNotHalt_iff is_valid_era_acceleration

private theorem evenNext_cascade_shift_one {x d x₁ d₁ : ℕ}
    (hc0 : IsCascadeState (.D x d) = true)
    (hno0 : NoUnderflowAt (.D x d))
    (hn : evenNext (.D x d) = some (.D x₁ d₁)) :
    d₁ = tauCas d ∧ d₁ % 2 = d % 2 ∧
    ∀ t : ℕ, evenNext (.D (x + t) d) = some (.D (x₁ + t) d₁) := by
  dsimp [IsCascadeState] at hc0
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · have hx2 : 2 * x ≥ d + 2 := by simp [hd0] at hc0; omega
    have hno' : minA (d + 2) ≤ 2 * x - d - 2 := by
      unfold NoUnderflowAt at hno0; dsimp only at hno0
      generalize minA (d + 2) = m2 at hno0 ⊢
      generalize minA (2 * x + 1) = m1 at hno0
      generalize minA (d + 3) = m3 at hno0
      generalize minA (2 * x - 1) = m0 at hno0
      split_ifs at hno0 <;> omega
    have hd_tau : tauCas d = psi (d + 2) + 2 := by unfold tauCas; simp [hd0]
    have hn' := hn
    dsimp [evenNext, drainBEven] at hn'
    split_ifs at hn' <;> try omega
    obtain ⟨hdr0, hnn0, _⟩ := drainB_eq_of_ge_minA (d + 2) (2 * x - d - 2) 2 hno'
    rw [hdr0] at hn'
    clear hdr0
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn'
    obtain ⟨hx₁_eq, hd₁_eq⟩ := hn'
    have hp := psi_parity (d + 2)
    have hdel := deltaA_parity (d + 2)
    have hd₁_tau : d₁ = tauCas d := by rw [hd_tau, ← hd₁_eq]
    have hd₁_par : d₁ % 2 = d % 2 := by
      clear hx₁_eq hnn0 hno' hn hc0 hd_tau hd₁_tau hdel
      generalize psi (d + 2) = p at hd₁_eq hp
      omega
    refine ⟨hd₁_tau, hd₁_par, ?_⟩
    intro t
    have hm_t : minA (d + 2) ≤ 2 * (x + t) - d - 2 := by
      clear hx₁_eq hd₁_eq hp hdel hd₁_tau hd₁_par hnn0 hn hc0 hd_tau hno0
      generalize minA (d + 2) = m2 at hno' ⊢
      omega
    dsimp [evenNext, drainBEven]
    split_ifs <;> try (clear hx₁_eq hd₁_eq hp hdel hd₁_tau hd₁_par hnn0 hno' hm_t hn hc0 hd_tau hno0; omega)
    obtain ⟨hdrt, hnn_t, _⟩ := drainB_eq_of_ge_minA (d + 2) (2 * (x + t) - d - 2) 2 hm_t
    rw [hdrt]
    clear hdrt
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq]
    refine ⟨?_, hd₁_eq⟩
    clear hd₁_eq hp hd₁_tau hd₁_par hno' hm_t hn hc0 hd_tau hno0
    generalize deltaA (d + 2) = del at hx₁_eq hnn0 hnn_t hdel ⊢
    omega
  · have hx5 : 2 * x ≥ d + 5 := by simp [hd1] at hc0; omega
    have hno' : minA (d + 3) ≤ 2 * x - d - 5 := by
      unfold NoUnderflowAt at hno0; dsimp only at hno0
      generalize minA (d + 2) = m2 at hno0
      generalize minA (2 * x + 1) = m1 at hno0
      generalize minA (d + 3) = m3 at hno0 ⊢
      generalize minA (2 * x - 1) = m0 at hno0
      split_ifs at hno0 <;> omega
    have hd_tau : tauCas d = psi (d + 3) + 5 := by unfold tauCas; simp [hd1]
    have hn' := hn
    dsimp [evenNext, drainBEven] at hn'
    split_ifs at hn' <;> try omega
    obtain ⟨hdr0, hnn0, _⟩ := drainB_eq_of_ge_minA (d + 3) (2 * x - d - 5) 5 hno'
    rw [hdr0] at hn'
    clear hdr0
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hn'
    obtain ⟨hx₁_eq, hd₁_eq⟩ := hn'
    have hp := psi_parity (d + 3)
    have hdel := deltaA_parity (d + 3)
    have hd₁_tau : d₁ = tauCas d := by rw [hd_tau, ← hd₁_eq]
    have hd₁_par : d₁ % 2 = d % 2 := by
      clear hx₁_eq hnn0 hno' hn hc0 hd_tau hd₁_tau hdel
      generalize psi (d + 3) = p at hd₁_eq hp
      omega
    refine ⟨hd₁_tau, hd₁_par, ?_⟩
    intro t
    have hm_t : minA (d + 3) ≤ 2 * (x + t) - d - 5 := by
      clear hx₁_eq hd₁_eq hp hdel hd₁_tau hd₁_par hnn0 hn hc0 hd_tau hno0
      generalize minA (d + 3) = m3 at hno' ⊢
      omega
    dsimp [evenNext, drainBEven]
    split_ifs <;> try (clear hx₁_eq hd₁_eq hp hdel hd₁_tau hd₁_par hnn0 hno' hm_t hn hc0 hd_tau hno0; omega)
    obtain ⟨hdrt, hnn_t, _⟩ := drainB_eq_of_ge_minA (d + 3) (2 * (x + t) - d - 5) 5 hm_t
    rw [hdrt]
    clear hdrt
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq]
    refine ⟨?_, hd₁_eq⟩
    clear hd₁_eq hp hd₁_tau hd₁_par hno' hm_t hn hc0 hd_tau hno0
    generalize deltaA (d + 3) = del at hx₁_eq hnn0 hnn_t hdel ⊢
    omega

/-- **Multi-Step Skew-Linear Cascade Law (`THM-MULTISTEP-CASCADE-SHIFT`)**:
Whenever `r` consecutive zero-underflow cascade steps take `.D x d` to `.D x_r d_r`, we have
`d_r = tauCas^[r] d`, `d_r % 2 = d % 2`, and for *every* `t : ℕ`, `r` cascade steps from
`.D (x + t) d` evaluate to `.D (x_r + t) d_r`. -/
theorem cascadeIter_shift_x : ∀ (r : ℕ) {x d x_r d_r : ℕ},
    (∀ k < r, ∀ sk, (Option.bind · evenNext)^[k] (some (.D x d)) = some sk →
      IsCascadeState sk = true ∧ NoUnderflowAt sk) →
    (Option.bind · evenNext)^[r] (some (.D x d)) = some (.D x_r d_r) →
    d_r = tauCas^[r] d ∧
    d_r % 2 = d % 2 ∧
    ∀ t : ℕ, (Option.bind · evenNext)^[r] (some (.D (x + t) d)) = some (.D (x_r + t) d_r)
  | 0, x, d, x_r, d_r, _, hr => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq, EvenState.D.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, rfl, fun _ => rfl⟩
  | r + 1, x, d, x_r, d_r, hall, hr => by
    obtain ⟨hc0, hno0⟩ := hall 0 (by omega) (.D x d) rfl
    rw [Function.iterate_succ_apply, Option.bind_some] at hr
    rcases hn : evenNext (.D x d) with _ | ⟨x₁, d₁⟩
    · exact absurd hn (evenNext_ne_none_of_noUnderflowAt hno0)
    · rw [hn] at hr
      have hstep_shift := evenNext_cascade_shift_one hc0 hno0 hn
      have hall' : ∀ k < r, ∀ sk, (Option.bind · evenNext)^[k] (some (.D x₁ d₁)) = some sk →
          IsCascadeState sk = true ∧ NoUnderflowAt sk := by
        intro k hk sk hsk
        apply hall (k + 1) (by omega) sk
        rw [Function.iterate_succ_apply, Option.bind_some, hn]
        exact hsk
      obtain ⟨hdr_eq, hpar_r, hshift_r⟩ := cascadeIter_shift_x r hall' hr
      refine ⟨?_, by omega, ?_⟩
      · rw [Function.iterate_succ_apply, ← hstep_shift.1, hdr_eq]
      · intro t
        rw [Function.iterate_succ_apply, Option.bind_some, hstep_shift.2.2 t, hshift_r t]

/-- Predicate asserting that every cascade step starting from `s` executes with zero underflows. -/
def AllNoUnderflowCascade (s : EvenState) : Prop :=
  if hc : IsCascadeState s = true then
    NoUnderflowAt s ∧
    match hn : evenNext s with
    | none => False
    | some s' =>
      have : evenX s' < evenX s := evenNext_cascade_x_lt hc hn
      AllNoUnderflowCascade s'
  else
    True
termination_by evenX s

theorem cascadeRun_parity_of_noUnderflow (s : EvenState) {x' d' : ℕ}
    (hno : AllNoUnderflowCascade s)
    (hcr : cascadeRun s = some (.D x' d')) :
    ∀ x d, s = .D x d → d' % 2 = d % 2 := by
  induction hx : evenX s using Nat.strong_induction_on generalizing s with
  | h k ih =>
    subst hx
    intro x d hs
    rw [AllNoUnderflowCascade] at hno
    rw [cascadeRun] at hcr
    by_cases hc : IsCascadeState s = true
    · simp only [hc, ↓reduceDIte] at hno hcr
      rcases hn : evenNext s with _ | s₁
      · rw [hn] at hno; exact False.elim hno.2
      · rw [hn] at hno hcr
        dsimp only at hno hcr
        have hlt := evenNext_cascade_x_lt hc hn
        rcases s₁ with ⟨x₁, d₁⟩
        have hd₁_par : d₁ % 2 = d % 2 := by
          subst hs
          have hstep_shift := evenNext_cascade_shift_one hc hno.1 hn
          exact hstep_shift.2.1
        have hrec := ih (evenX (.D x₁ d₁)) hlt (.D x₁ d₁) hno.2 hcr rfl x₁ d₁ rfl
        omega
    · simp only [hc] at hcr
      rw [hs] at hcr
      cases hcr
      rfl

/-- **Theorem (`THM-ERA-TURNAROUND-PARITY-FLIP`)**:
Across every zero-underflow era starting at a turnaround state `.D x d` (past `x = 0 ∧ d % 2 = 1`),
`eraNext (.D x d) = some (.D x' d')` strictly flips `d % 2` (`d' % 2 = 1 - d % 2`), explaining why
turnaround `d`-parity strictly alternates `0, 1, 0, 1, ...` across eras. -/
theorem eraNext_turnaround_parity_flip {x d x₁ d₁ x' d' : ℕ}
    (hturn : IsCascadeState (.D x d) = false)
    (hnot0 : ¬ (x = 0 ∧ d % 2 = 1))
    (hno0 : NoUnderflowAt (.D x d))
    (hstep0 : evenNext (.D x d) = some (.D x₁ d₁))
    (hno_cas : AllNoUnderflowCascade (.D x₁ d₁))
    (hera : eraNext (.D x d) = some (.D x' d')) :
    d' % 2 = 1 - d % 2 := by
  unfold eraNext at hera
  rw [hstep0] at hera
  dsimp only at hera
  have hcas_par := cascadeRun_parity_of_noUnderflow (.D x₁ d₁) hno_cas hera x₁ d₁ rfl
  dsimp [IsCascadeState] at hturn
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · have hx_le : 2 * x ≤ d := by simp [hd0] at hturn; omega
    have hm0 : minA (2 * x + 1) ≤ d + 1 - 2 * x := by
      unfold NoUnderflowAt at hno0; dsimp only at hno0
      generalize minA (d + 2) = m2 at hno0
      generalize minA (2 * x + 1) = m1 at hno0 ⊢
      generalize minA (d + 3) = m3 at hno0
      generalize minA (2 * x - 1) = m0 at hno0
      split_ifs at hno0 <;> omega
    obtain ⟨_, hs₁, _, _⟩ := evenNext_even_turnaround_mass_law hd0 hx_le hm0
    rw [hstep0] at hs₁
    cases hs₁
    have hp := psi_parity (2 * x + 1)
    generalize psi (2 * x + 1) = p at hcas_par hp
    omega
  · have hx1 : 1 ≤ x := by omega
    have hx_le : 2 * x ≤ d + 3 := by simp [hd1] at hturn; omega
    have hm0 : minA (2 * x - 1) ≤ d + 4 - 2 * x := by
      unfold NoUnderflowAt at hno0; dsimp only at hno0
      generalize minA (d + 2) = m2 at hno0
      generalize minA (2 * x + 1) = m1 at hno0
      generalize minA (d + 3) = m3 at hno0
      generalize minA (2 * x - 1) = m0 at hno0 ⊢
      split_ifs at hno0 <;> omega
    obtain ⟨_, hs₁, _, _⟩ := evenNext_odd_turnaround_mass_law hd1 hx1 hx_le hm0
    rw [hstep0] at hs₁
    cases hs₁
    have hp := psi_parity (2 * x - 1)
    generalize psi (2 * x - 1) = p at hcas_par hp
    omega

/-! ## 3. Exact Ternary-Möbius Projective Map & Gauss Continued-Fraction Comparison -/

private theorem rat_div_mul_cancel {a b : ℚ} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

private theorem rat_div_eq_of_mul_eq {a b c : ℚ} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  rw [h, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hb, mul_one]

private theorem rat_div_lt_of_lt_mul {a b c : ℚ} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  have hm := mul_lt_mul_of_pos_right h hb_inv
  rwa [← div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ (ne_of_gt hb), mul_one] at hm

private theorem rat_lt_div_of_mul_lt {a b c : ℚ} (hb : 0 < b) (h : c * b < a) : c < a / b := by
  calc c = (c * b) * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hb), mul_one]
    _ < a * b⁻¹ := mul_lt_mul_of_pos_right h (inv_pos.mpr hb)
    _ = a / b := (div_eq_mul_inv a b).symm

private theorem rat_le_div_of_mul_le {a b c : ℚ} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (rat_lt_div_of_mul_lt hb hlt)
  · exact le_of_eq (rat_div_eq_of_mul_eq (ne_of_gt hb) heq.symm).symm

private theorem rat_div_le_of_le_mul {a b c : ℚ} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (rat_div_lt_of_lt_mul hb hlt)
  · exact le_of_eq (rat_div_eq_of_mul_eq (ne_of_gt hb) heq)

private theorem rat_pow3_pos (n : ℕ) : (0 : ℚ) < (3 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ']; linarith

private theorem rat_pow3_ge_one (n : ℕ) : (1 : ℚ) ≤ (3 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ']; linarith

/-- The 2-branch ternary-Möbius projective map governing `w = d / (4 * x + d) ∈ (0, 1)`. -/
def ternaryMobius (w : ℚ) : ℚ :=
  if 3 * w < 1 then 3 * w else 3 * (1 - w) / (1 + 3 * w)

/-- Inverse of the Cascade branch (`w ↦ w / 3`). -/
def invCas (w : ℚ) : ℚ := w / 3

/-- Inverse of the Turnaround branch (`w ↦ (3 - w) / (3 * (1 + w))`). -/
def invTurn (w : ℚ) : ℚ := (3 - w) / (3 * (1 + w))

/-- Unnormalized Gauss invariant density `ρ(w) = 1 / (1 + w)`. -/
def gaussDensity (w : ℚ) : ℚ := 1 / (1 + w)

/-- Multiplicative Gauss measure factor `(1 + v) / (1 + u)` whose binary logarithm is the exact
Gauss measure `∫_u^v dw / ((1 + w) ln 2)`. -/
def gaussRatio (u v : ℚ) : ℚ := (1 + v) / (1 + u)

theorem ternaryMobius_maps_unit_interval {w : ℚ} (hw0 : 0 < w) (hw1 : w < 1) :
    0 < ternaryMobius w ∧ ternaryMobius w ≤ 1 := by
  unfold ternaryMobius
  split_ifs with hcas
  · exact ⟨by linarith, by linarith⟩
  · refine ⟨rat_lt_div_of_mul_lt (by linarith) (by linarith),
            rat_div_le_of_le_mul (by linarith) (by linarith)⟩

theorem ternaryMobius_invCas {w : ℚ} (hw0 : 0 < w) (hw1 : w < 1) :
    0 < invCas w ∧ 3 * invCas w < 1 ∧ ternaryMobius (invCas w) = w := by
  unfold invCas ternaryMobius
  have h1 : 0 < w / 3 := rat_lt_div_of_mul_lt (by linarith) (by linarith)
  have h2 : 3 * (w / 3) = w := by ring
  have h3 : 3 * (w / 3) < 1 := by linarith
  refine ⟨h1, h3, ?_⟩
  simp only [h3, ↓reduceIte]
  exact h2

theorem ternaryMobius_invTurn {w : ℚ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    1 ≤ 3 * invTurn w ∧ invTurn w < 1 ∧ ternaryMobius (invTurn w) = w := by
  unfold invTurn ternaryMobius
  have hden : 0 < 3 * (1 + w) := by linarith
  have hy_mul : ((3 - w) / (3 * (1 + w))) * (3 * (1 + w)) = 3 - w :=
    rat_div_mul_cancel (ne_of_gt hden)
  have h3ge : 1 ≤ 3 * ((3 - w) / (3 * (1 + w))) := by
    have heq : 3 * ((3 - w) / (3 * (1 + w))) = (3 - w) / (1 + w) := by
      apply (rat_div_eq_of_mul_eq (by linarith) ?_).symm
      calc 3 - w = ((3 - w) / (3 * (1 + w))) * (3 * (1 + w)) := hy_mul.symm
        _ = 3 * ((3 - w) / (3 * (1 + w))) * (1 + w) := by ring
    rw [heq]
    exact rat_le_div_of_mul_le (by linarith) (by linarith)
  have hlt1 : (3 - w) / (3 * (1 + w)) < 1 :=
    rat_div_lt_of_lt_mul hden (by linarith)
  have hnot : ¬ (3 * ((3 - w) / (3 * (1 + w))) < 1) := by linarith
  simp only [hnot, ↓reduceIte]
  refine ⟨h3ge, hlt1, ?_⟩
  set y := (3 - w) / (3 * (1 + w))
  have h13y : (1 + 3 * y) * (1 + w) = 4 := by
    calc (1 + 3 * y) * (1 + w) = (1 + w) + y * (3 * (1 + w)) := by ring
      _ = (1 + w) + (3 - w) := by rw [hy_mul]
      _ = 4 := by ring
  have h13y_ne : 1 + 3 * y ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h13y; linarith
  apply rat_div_eq_of_mul_eq h13y_ne
  apply mul_right_cancel₀ (show (1 + w) ≠ 0 by linarith)
  calc 3 * (1 - y) * (1 + w) = 3 * (1 + w) - y * (3 * (1 + w)) := by ring
    _ = 3 * (1 + w) - (3 - w) := by rw [hy_mul]
    _ = w * 4 := by ring
    _ = w * ((1 + 3 * y) * (1 + w)) := by rw [h13y]
    _ = w * (1 + 3 * y) * (1 + w) := by ring

private theorem invTurn_add_one_mul {u : ℚ} (hu : -1 < u) :
    (1 + invTurn u) * (3 * (1 + u)) = 2 * (3 + u) := by
  unfold invTurn
  have hm := rat_div_mul_cancel (a := 3 - u) (show 3 * (1 + u) ≠ 0 by linarith)
  calc (1 + (3 - u) / (3 * (1 + u))) * (3 * (1 + u))
      = 3 * (1 + u) + ((3 - u) / (3 * (1 + u))) * (3 * (1 + u)) := by ring
    _ = 3 * (1 + u) + (3 - u) := by rw [hm]
    _ = 2 * (3 + u) := by ring

/-- **Theorem (`THM-TERNARY-MOBIUS-GAUSS-PF-FIXED-POINT`)**:
The classical Gauss density `ρ(w) = 1 / (1 + w)` is an **exact fixed point** of the Perron–Frobenius
transfer operator of `ternaryMobius`:
`(1 / 3) * ρ(w / 3) + (4 / (3 * (1 + w) ^ 2)) * ρ((3 - w) / (3 * (1 + w))) = ρ(w)`.
This algebraic identity explains why the empirical histogram of `w_t = d_t / (4 * x_t + d_t)`
matches the Gauss density `1 / ((1 + w) ln 2)` despite #623 NOT executing Euclidean subtraction. -/
theorem ternaryMobius_perron_frobenius_gauss {w : ℚ} (hw : -1 < w) :
    (1 / 3 : ℚ) * gaussDensity (invCas w) +
      (4 / (3 * (1 + w) ^ 2)) * gaussDensity (invTurn w) =
    gaussDensity w := by
  have h1w : (1 + w) ≠ 0 := by linarith
  have h3w : (3 + w) ≠ 0 := by linarith
  have hcas_add : (1 + invCas w) * 3 = 3 + w := by unfold invCas; ring
  have hcas_ne : 1 + invCas w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hcas_add; exact h3w hcas_add.symm
  have hturn_add := invTurn_add_one_mul hw
  have hturn_ne : 1 + invTurn w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hturn_add; linarith
  have hden2 : 3 * (1 + w) ^ 2 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 2 h1w)
  unfold gaussDensity
  have ht1 : (1 / 3 : ℚ) * (1 / (1 + invCas w)) = 1 / (3 + w) := by
    apply mul_right_cancel₀ (mul_ne_zero (show (3 : ℚ) ≠ 0 by linarith) (mul_ne_zero hcas_ne h3w))
    have c1 := rat_div_mul_cancel (a := (1 : ℚ)) (show (3 : ℚ) ≠ 0 by linarith)
    have c2 := rat_div_mul_cancel (a := (1 : ℚ)) hcas_ne
    have c3 := rat_div_mul_cancel (a := (1 : ℚ)) h3w
    calc (1 / 3 : ℚ) * (1 / (1 + invCas w)) * (3 * ((1 + invCas w) * (3 + w)))
        = ((1 / 3 : ℚ) * 3) * ((1 / (1 + invCas w)) * (1 + invCas w)) * (3 + w) := by ring
      _ = 1 * 1 * (3 + w) := by rw [c1, c2]
      _ = 1 * ((1 + invCas w) * 3) := by rw [← hcas_add]; ring
      _ = ((1 / (3 + w)) * (3 + w)) * (3 * (1 + invCas w)) := by rw [c3]; ring
      _ = (1 / (3 + w)) * (3 * ((1 + invCas w) * (3 + w))) := by ring
  have ht2 : (4 / (3 * (1 + w) ^ 2)) * (1 / (1 + invTurn w)) = 2 / ((1 + w) * (3 + w)) := by
    have hprod_ne : (1 + w) * (3 + w) ≠ 0 := mul_ne_zero h1w h3w
    apply mul_right_cancel₀ (mul_ne_zero hden2 (mul_ne_zero hturn_ne hprod_ne))
    have c1 := rat_div_mul_cancel (a := (4 : ℚ)) hden2
    have c2 := rat_div_mul_cancel (a := (1 : ℚ)) hturn_ne
    have c3 := rat_div_mul_cancel (a := (2 : ℚ)) hprod_ne
    calc (4 / (3 * (1 + w) ^ 2)) * (1 / (1 + invTurn w)) *
            (3 * (1 + w) ^ 2 * ((1 + invTurn w) * ((1 + w) * (3 + w))))
        = ((4 / (3 * (1 + w) ^ 2)) * (3 * (1 + w) ^ 2)) *
            ((1 / (1 + invTurn w)) * (1 + invTurn w)) * ((1 + w) * (3 + w)) := by ring
      _ = 4 * 1 * ((1 + w) * (3 + w)) := by rw [c1, c2]
      _ = 2 * (1 + w) * (2 * (3 + w)) := by ring
      _ = 2 * (1 + w) * ((1 + invTurn w) * (3 * (1 + w))) := by rw [hturn_add]
      _ = 2 * (3 * (1 + w) ^ 2 * (1 + invTurn w)) := by ring
      _ = ((2 / ((1 + w) * (3 + w))) * ((1 + w) * (3 + w))) *
            (3 * (1 + w) ^ 2 * (1 + invTurn w)) := by rw [c3]
      _ = (2 / ((1 + w) * (3 + w))) *
            (3 * (1 + w) ^ 2 * ((1 + invTurn w) * ((1 + w) * (3 + w)))) := by ring
  rw [ht1, ht2]
  have hprod_ne : (1 + w) * (3 + w) ≠ 0 := mul_ne_zero h1w h3w
  apply mul_right_cancel₀ hprod_ne
  have c1 := rat_div_mul_cancel (a := (1 : ℚ)) h3w
  have c2 := rat_div_mul_cancel (a := (2 : ℚ)) hprod_ne
  have c3 := rat_div_mul_cancel (a := (1 : ℚ)) h1w
  calc (1 / (3 + w) + 2 / ((1 + w) * (3 + w))) * ((1 + w) * (3 + w))
      = ((1 / (3 + w)) * (3 + w)) * (1 + w) +
          (2 / ((1 + w) * (3 + w))) * ((1 + w) * (3 + w)) := by ring
    _ = 1 * (1 + w) + 2 := by rw [c1, c2]
    _ = 1 * (3 + w) := by ring
    _ = ((1 / (1 + w)) * (1 + w)) * (3 + w) := by rw [c3]
    _ = (1 / (1 + w)) * ((1 + w) * (3 + w)) := by ring

/-- **Theorem (`THM-TERNARY-MOBIUS-PRESERVES-GAUSS-MEASURE`)**:
For every interval `[a, b]` (`a, b > -1`), the preimage `F⁻¹([a, b]) = [invCas a, invCas b] ⊔
[invTurn b, invTurn a]` multiplicatively preserves `gaussRatio`, i.e., preserves the exact Gauss
integral `∫_a^b dw / ((1 + w) ln 2) = log₂((1 + b) / (1 + a))`. -/
theorem ternaryMobius_preserves_gauss_ratio {a b : ℚ} (ha : -1 < a) (hb : -1 < b) :
    gaussRatio (invCas a) (invCas b) * gaussRatio (invTurn b) (invTurn a) = gaussRatio a b := by
  have h1a : 1 + a ≠ 0 := by linarith
  have h1b : 1 + b ≠ 0 := by linarith
  have h3a : 3 + a ≠ 0 := by linarith
  have h3b : 3 + b ≠ 0 := by linarith
  have hca : (1 + invCas a) * 3 = 3 + a := by unfold invCas; ring
  have hcb : (1 + invCas b) * 3 = 3 + b := by unfold invCas; ring
  have hca_ne : 1 + invCas a ≠ 0 := by intro h0; rw [h0, zero_mul] at hca; exact h3a hca.symm
  have htb := invTurn_add_one_mul hb
  have hta := invTurn_add_one_mul ha
  have htb_ne : 1 + invTurn b ≠ 0 := by intro h0; rw [h0, zero_mul] at htb; linarith
  unfold gaussRatio
  apply mul_right_cancel₀
    (mul_ne_zero hca_ne (mul_ne_zero htb_ne (mul_ne_zero h1a (mul_ne_zero (show (9 : ℚ) ≠ 0 by linarith) h1b))))
  have c1 := rat_div_mul_cancel (a := 1 + invCas b) hca_ne
  have c2 := rat_div_mul_cancel (a := 1 + invTurn a) htb_ne
  have c3 := rat_div_mul_cancel (a := 1 + b) h1a
  calc ((1 + invCas b) / (1 + invCas a)) * ((1 + invTurn a) / (1 + invTurn b)) *
          ((1 + invCas a) * ((1 + invTurn b) * ((1 + a) * (9 * (1 + b)))))
      = (((1 + invCas b) / (1 + invCas a)) * (1 + invCas a)) *
          (((1 + invTurn a) / (1 + invTurn b)) * (1 + invTurn b)) *
          ((1 + a) * (9 * (1 + b))) := by ring
    _ = (1 + invCas b) * (1 + invTurn a) * ((1 + a) * (9 * (1 + b))) := by rw [c1, c2]
    _ = ((1 + invCas b) * 3) * ((1 + invTurn a) * (3 * (1 + a))) * (1 + b) := by ring
    _ = (3 + b) * (2 * (3 + a)) * (1 + b) := by rw [hcb, hta]
    _ = (1 + b) * ((3 + a) * (2 * (3 + b))) := by ring
    _ = (1 + b) * (((1 + invCas a) * 3) * ((1 + invTurn b) * (3 * (1 + b)))) := by rw [hca, htb]
    _ = (((1 + b) / (1 + a)) * (1 + a)) *
          ((1 + invCas a) * ((1 + invTurn b) * (9 * (1 + b)))) := by rw [c3]; ring
    _ = ((1 + b) / (1 + a)) *
          ((1 + invCas a) * ((1 + invTurn b) * ((1 + a) * (9 * (1 + b))))) := by ring

/-- Exact `r`-cascade turnaround partition boundary `y_r = (3 ^ (r + 1) - 1) / (3 * (3 ^ r + 1))`. -/
def eraBoundary (r : ℕ) : ℚ :=
  ((3 : ℚ) ^ (r + 1) - 1) / (3 * ((3 : ℚ) ^ r + 1))

/-- Exact `r`-cascade induced Era-Return branch `T_r(y) = 3 ^ r * (3 * (1 - y) / (1 + 3 * y))` on
`(y_r, y_{r+1}] → [1/3, 1)`. -/
def eraBranch (r : ℕ) (y : ℚ) : ℚ :=
  (3 : ℚ) ^ r * (3 * (1 - y) / (1 + 3 * y))

theorem eraBoundary_zero : eraBoundary 0 = 1 / 3 := by
  unfold eraBoundary; norm_num

private theorem eraBoundary_mul_den (r : ℕ) :
    eraBoundary r * (3 * ((3 : ℚ) ^ r + 1)) = (3 : ℚ) ^ (r + 1) - 1 := by
  unfold eraBoundary
  have hp := rat_pow3_pos r
  exact rat_div_mul_cancel (by linarith)

private theorem one_add_three_eraBoundary (r : ℕ) :
    (1 + 3 * eraBoundary r) * ((3 : ℚ) ^ r + 1) = 4 * (3 : ℚ) ^ r := by
  have hm := eraBoundary_mul_den r
  have hp : (3 : ℚ) ^ (r + 1) = 3 * (3 : ℚ) ^ r := pow_succ' 3 r
  calc (1 + 3 * eraBoundary r) * ((3 : ℚ) ^ r + 1)
      = ((3 : ℚ) ^ r + 1) + eraBoundary r * (3 * ((3 : ℚ) ^ r + 1)) := by ring
    _ = ((3 : ℚ) ^ r + 1) + ((3 : ℚ) ^ (r + 1) - 1) := by rw [hm]
    _ = 4 * (3 : ℚ) ^ r := by rw [hp]; ring

private theorem one_sub_eraBoundary (r : ℕ) :
    (1 - eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1)) = 4 := by
  have hm := eraBoundary_mul_den r
  have hp : (3 : ℚ) ^ (r + 1) = 3 * (3 : ℚ) ^ r := pow_succ' 3 r
  calc (1 - eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1))
      = 3 * ((3 : ℚ) ^ r + 1) - eraBoundary r * (3 * ((3 : ℚ) ^ r + 1)) := by ring
    _ = 3 * ((3 : ℚ) ^ r + 1) - ((3 : ℚ) ^ (r + 1) - 1) := by rw [hm]
    _ = 4 := by rw [hp]; ring

theorem eraBoundary_strict_mono (r : ℕ) :
    eraBoundary r < eraBoundary (r + 1) ∧ eraBoundary (r + 1) < 1 := by
  have hp0 := rat_pow3_pos r
  have hp1 := rat_pow3_pos (r + 1)
  have hd0 : 0 < 3 * ((3 : ℚ) ^ r + 1) := by linarith
  have hd1 : 0 < 3 * ((3 : ℚ) ^ (r + 1) + 1) := by linarith
  have hs0 := one_sub_eraBoundary r
  have hs1 := one_sub_eraBoundary (r + 1)
  have hlt1 : eraBoundary (r + 1) < 1 := by
    by_contra hge
    have : (1 - eraBoundary (r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd1)
    linarith
  refine ⟨?_, hlt1⟩
  have hdiff : (eraBoundary (r + 1) - eraBoundary r) *
      ((3 * ((3 : ℚ) ^ r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1))) = 24 * (3 : ℚ) ^ r := by
    have hp : (3 : ℚ) ^ (r + 1) = 3 * (3 : ℚ) ^ r := pow_succ' 3 r
    calc (eraBoundary (r + 1) - eraBoundary r) *
            ((3 * ((3 : ℚ) ^ r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1)))
        = ((1 - eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1))) * (3 * ((3 : ℚ) ^ (r + 1) + 1)) -
            ((1 - eraBoundary (r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1))) *
              (3 * ((3 : ℚ) ^ r + 1)) := by ring
      _ = 4 * (3 * ((3 : ℚ) ^ (r + 1) + 1)) - 4 * (3 * ((3 : ℚ) ^ r + 1)) := by rw [hs0, hs1]
      _ = 24 * (3 : ℚ) ^ r := by rw [hp]; ring
  by_contra hle
  have hnp : (eraBoundary (r + 1) - eraBoundary r) *
      ((3 * ((3 : ℚ) ^ r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (mul_pos hd0 hd1))
  linarith

/-- **Full-Branch Endpoint Theorem (`THM-ERA-FULL-BRANCH`)**:
Every `r`-cascade era branch `eraBranch r` maps the left endpoint `eraBoundary r` to `1` and the
right endpoint `eraBoundary (r + 1)` to `1 / 3`, making `(y_r, y_{r+1}] → [1/3, 1)` a full Markov
branch for every `r ≥ 0`. -/
theorem eraBranch_endpoints (r : ℕ) :
    eraBranch r (eraBoundary r) = 1 ∧ eraBranch r (eraBoundary (r + 1)) = 1 / 3 := by
  have hp0 := rat_pow3_pos r
  have hp1 := rat_pow3_pos (r + 1)
  have ha0 := one_add_three_eraBoundary r
  have ha1 := one_add_three_eraBoundary (r + 1)
  have hs0 := one_sub_eraBoundary r
  have hs1 := one_sub_eraBoundary (r + 1)
  have hne0 : 1 + 3 * eraBoundary r ≠ 0 := by
    intro h0; rw [h0, zero_mul] at ha0; linarith
  have hne1 : 1 + 3 * eraBoundary (r + 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at ha1; linarith
  unfold eraBranch
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero hne0 (show ((3 : ℚ) ^ r + 1) ≠ 0 by linarith))
    have c0 := rat_div_mul_cancel (a := 3 * (1 - eraBoundary r)) hne0
    calc (3 : ℚ) ^ r * (3 * (1 - eraBoundary r) / (1 + 3 * eraBoundary r)) *
            ((1 + 3 * eraBoundary r) * ((3 : ℚ) ^ r + 1))
        = (3 : ℚ) ^ r * ((3 * (1 - eraBoundary r) / (1 + 3 * eraBoundary r)) *
            (1 + 3 * eraBoundary r)) * ((3 : ℚ) ^ r + 1) := by ring
      _ = (3 : ℚ) ^ r * ((1 - eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1))) := by rw [c0]; ring
      _ = 4 * (3 : ℚ) ^ r := by rw [hs0]; ring
      _ = 1 * ((1 + 3 * eraBoundary r) * ((3 : ℚ) ^ r + 1)) := by rw [ha0]; ring
  · apply mul_right_cancel₀
      (mul_ne_zero (show (3 : ℚ) ≠ 0 by linarith)
        (mul_ne_zero hne1 (show ((3 : ℚ) ^ (r + 1) + 1) ≠ 0 by linarith)))
    have c1 := rat_div_mul_cancel (a := 3 * (1 - eraBoundary (r + 1))) hne1
    have c3 := rat_div_mul_cancel (a := (1 : ℚ)) (show (3 : ℚ) ≠ 0 by linarith)
    have hpow : (3 : ℚ) ^ (r + 1) = 3 * (3 : ℚ) ^ r := pow_succ' 3 r
    calc (3 : ℚ) ^ r * (3 * (1 - eraBoundary (r + 1)) / (1 + 3 * eraBoundary (r + 1))) *
            (3 * ((1 + 3 * eraBoundary (r + 1)) * ((3 : ℚ) ^ (r + 1) + 1)))
        = 3 * (3 : ℚ) ^ r *
            ((3 * (1 - eraBoundary (r + 1)) / (1 + 3 * eraBoundary (r + 1))) *
              (1 + 3 * eraBoundary (r + 1))) * ((3 : ℚ) ^ (r + 1) + 1) := by ring
      _ = 3 * (3 : ℚ) ^ r *
            ((1 - eraBoundary (r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1))) := by rw [c1]; ring
      _ = 4 * (3 : ℚ) ^ (r + 1) := by rw [hs1, hpow]; ring
      _ = ((1 / 3 : ℚ) * 3) * ((1 + 3 * eraBoundary (r + 1)) * ((3 : ℚ) ^ (r + 1) + 1)) := by
          rw [c3, ha1]; ring
      _ = (1 / 3 : ℚ) * (3 * ((1 + 3 * eraBoundary (r + 1)) * ((3 : ℚ) ^ (r + 1) + 1))) := by ring

private theorem eraBoundary_ge_one_third (r : ℕ) : (1 / 3 : ℚ) ≤ eraBoundary r := by
  induction r with
  | zero => rw [eraBoundary_zero]
  | succ k ih => exact le_of_lt (lt_of_le_of_lt ih (eraBoundary_strict_mono k).1)

/-- **Uniform Hyperbolic Expansion Theorem (`THM-ERA-UNIFORM-EXPANSION`)**:
Every branch `eraBranch r` is strictly decreasing and **uniformly expanding by at least `4 / 3`**
across its entire cylinder `[eraBoundary r, eraBoundary (r + 1)]`:
`(4 / 3) * (v - u) ≤ eraBranch r u - eraBranch r v` for all `eraBoundary r ≤ u < v ≤ eraBoundary (r + 1)`. -/
theorem eraBranch_uniform_expansion {r : ℕ} {u v : ℚ}
    (hu_ge : eraBoundary r ≤ u) (huv : u < v) (hv_le : v ≤ eraBoundary (r + 1)) :
    (4 / 3 : ℚ) * (v - u) ≤ eraBranch r u - eraBranch r v := by
  have hp0 := rat_pow3_ge_one r
  have hb0_ge := eraBoundary_ge_one_third r
  have h1u : 0 < 1 + 3 * u := by linarith
  have h1v : 0 < 1 + 3 * v := by linarith
  have diff_mul : (eraBranch r u - eraBranch r v) * ((1 + 3 * u) * (1 + 3 * v)) =
      12 * (3 : ℚ) ^ r * (v - u) := by
    unfold eraBranch
    have cu := rat_div_mul_cancel (a := 3 * (1 - u)) (ne_of_gt h1u)
    have cv := rat_div_mul_cancel (a := 3 * (1 - v)) (ne_of_gt h1v)
    calc ((3 : ℚ) ^ r * (3 * (1 - u) / (1 + 3 * u)) -
            (3 : ℚ) ^ r * (3 * (1 - v) / (1 + 3 * v))) * ((1 + 3 * u) * (1 + 3 * v))
        = (3 : ℚ) ^ r * ((3 * (1 - u) / (1 + 3 * u)) * (1 + 3 * u)) * (1 + 3 * v) -
            (3 : ℚ) ^ r * ((3 * (1 - v) / (1 + 3 * v)) * (1 + 3 * v)) * (1 + 3 * u) := by ring
      _ = (3 : ℚ) ^ r * (3 * (1 - u)) * (1 + 3 * v) -
            (3 : ℚ) ^ r * (3 * (1 - v)) * (1 + 3 * u) := by rw [cu, cv]
      _ = 12 * (3 : ℚ) ^ r * (v - u) := by ring
  set P : ℚ := (3 : ℚ) ^ (r + 1) + 1
  have hP_eq : P = 3 * (3 : ℚ) ^ r + 1 := by dsimp [P]; rw [pow_succ']
  have hP_pos : 0 < P := by linarith
  have hbound_y : (1 + 3 * eraBoundary (r + 1)) * P = 12 * (3 : ℚ) ^ r := by
    have ha := one_add_three_eraBoundary (r + 1)
    have hpow : (3 : ℚ) ^ (r + 1) = 3 * (3 : ℚ) ^ r := pow_succ' 3 r
    dsimp [P]; rw [ha, hpow]; ring
  have huP : (1 + 3 * u) * P ≤ 12 * (3 : ℚ) ^ r := by
    calc (1 + 3 * u) * P ≤ (1 + 3 * eraBoundary (r + 1)) * P :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hP_pos)
      _ = 12 * (3 : ℚ) ^ r := hbound_y
  have hvP : (1 + 3 * v) * P ≤ 12 * (3 : ℚ) ^ r := by
    calc (1 + 3 * v) * P ≤ (1 + 3 * eraBoundary (r + 1)) * P :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hP_pos)
      _ = 12 * (3 : ℚ) ^ r := hbound_y
  have huvP : ((1 + 3 * u) * (1 + 3 * v)) * P ^ 2 ≤ 144 * ((3 : ℚ) ^ r) ^ 2 := by
    calc ((1 + 3 * u) * (1 + 3 * v)) * P ^ 2
        = ((1 + 3 * u) * P) * ((1 + 3 * v) * P) := by ring
      _ ≤ (12 * (3 : ℚ) ^ r) * ((1 + 3 * v) * P) :=
          mul_le_mul_of_nonneg_right huP (le_of_lt (mul_pos h1v hP_pos))
      _ ≤ (12 * (3 : ℚ) ^ r) * (12 * (3 : ℚ) ^ r) :=
          mul_le_mul_of_nonneg_left hvP (by linarith)
      _ = 144 * ((3 : ℚ) ^ r) ^ 2 := by ring
  have hpoly : 16 * (3 : ℚ) ^ r ≤ P ^ 2 := by
    have hdiff : P ^ 2 - 16 * (3 : ℚ) ^ r = (9 * (3 : ℚ) ^ r - 1) * ((3 : ℚ) ^ r - 1) := by
      rw [hP_eq]; ring
    have hnn : 0 ≤ (9 * (3 : ℚ) ^ r - 1) * ((3 : ℚ) ^ r - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hden_pos : 0 < 3 * ((1 + 3 * u) * (1 + 3 * v)) * P ^ 2 :=
    mul_pos (mul_pos (by linarith) (mul_pos h1u h1v)) (pow_pos hP_pos 2)
  have hmain : ((4 / 3 : ℚ) * (v - u)) * (3 * ((1 + 3 * u) * (1 + 3 * v)) * P ^ 2) ≤
      (eraBranch r u - eraBranch r v) * (3 * ((1 + 3 * u) * (1 + 3 * v)) * P ^ 2) := by
    have c43 := rat_div_mul_cancel (a := (4 : ℚ)) (show (3 : ℚ) ≠ 0 by linarith)
    calc ((4 / 3 : ℚ) * (v - u)) * (3 * ((1 + 3 * u) * (1 + 3 * v)) * P ^ 2)
        = ((4 / 3 : ℚ) * 3) * (v - u) * (((1 + 3 * u) * (1 + 3 * v)) * P ^ 2) := by ring
      _ = 4 * (v - u) * (((1 + 3 * u) * (1 + 3 * v)) * P ^ 2) := by rw [c43]
      _ ≤ 4 * (v - u) * (144 * ((3 : ℚ) ^ r) ^ 2) :=
          mul_le_mul_of_nonneg_left huvP (by linarith)
      _ = 36 * (3 : ℚ) ^ r * (v - u) * (16 * (3 : ℚ) ^ r) := by ring
      _ ≤ 36 * (3 : ℚ) ^ r * (v - u) * P ^ 2 :=
          mul_le_mul_of_nonneg_left hpoly (mul_nonneg (by linarith) (by linarith))
      _ = 3 * (12 * (3 : ℚ) ^ r * (v - u)) * P ^ 2 := by ring
      _ = 3 * ((eraBranch r u - eraBranch r v) * ((1 + 3 * u) * (1 + 3 * v))) * P ^ 2 := by
          rw [diff_mul]
      _ = (eraBranch r u - eraBranch r v) * (3 * ((1 + 3 * u) * (1 + 3 * v)) * P ^ 2) := by ring
  by_contra hlt
  have hstrict := mul_lt_mul_of_pos_right (lt_of_not_ge hlt) hden_pos
  linarith

/-- **Theorem (`THM-ERA-LENGTH-EXPONENTIAL-LAW`)**:
The exact Gauss measure factor `gaussRatio (eraBoundary r) (eraBoundary (r + 1))` of the `r`-cascade
era cylinder equals `1 + 4 * 3 ^ r / (3 ^ (r + 1) + 1) ^ 2` (decaying exponentially as `Θ(3⁻ʳ)`
rather than the `Θ(k⁻²)` heavy tail of classical Gauss continued-fraction digits), and telescopes
from `0` to `N` as `3 * (3 ^ (N + 1) + 1) / (2 * (3 ^ (N + 1) + 3)) → 3 / 2`. -/
theorem eraCylinder_gaussRatio_excess (r : ℕ) :
    gaussRatio (eraBoundary r) (eraBoundary (r + 1)) =
      1 + 4 * (3 : ℚ) ^ r / ((3 : ℚ) ^ (r + 1) + 1) ^ 2 := by
  have hp0 := rat_pow3_pos r
  have hp1 := rat_pow3_pos (r + 1)
  have hb0 : (1 + eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1)) = 2 * ((3 : ℚ) ^ (r + 1) + 1) := by
    have hm := eraBoundary_mul_den r
    calc (1 + eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1))
        = 3 * ((3 : ℚ) ^ r + 1) + eraBoundary r * (3 * ((3 : ℚ) ^ r + 1)) := by ring
      _ = 3 * ((3 : ℚ) ^ r + 1) + ((3 : ℚ) ^ (r + 1) - 1) := by rw [hm]
      _ = 2 * ((3 : ℚ) ^ (r + 1) + 1) := by rw [pow_succ']; ring
  have hb1 : (1 + eraBoundary (r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1)) =
      2 * ((3 : ℚ) ^ (r + 2) + 1) := by
    have hm := eraBoundary_mul_den (r + 1)
    calc (1 + eraBoundary (r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1))
        = 3 * ((3 : ℚ) ^ (r + 1) + 1) +
            eraBoundary (r + 1) * (3 * ((3 : ℚ) ^ (r + 1) + 1)) := by ring
      _ = 3 * ((3 : ℚ) ^ (r + 1) + 1) + ((3 : ℚ) ^ (r + 2) - 1) := by rw [hm]
      _ = 2 * ((3 : ℚ) ^ (r + 2) + 1) := by rw [pow_succ' 3 (r + 1)]; ring
  have h1r_ne : 1 + eraBoundary r ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hb0; linarith
  have hsq_ne : ((3 : ℚ) ^ (r + 1) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  unfold gaussRatio
  apply mul_right_cancel₀
    (mul_ne_zero h1r_ne (mul_ne_zero (show 3 * ((3 : ℚ) ^ r + 1) ≠ 0 by linarith)
      (mul_ne_zero (show (3 : ℚ) ≠ 0 by linarith) hsq_ne)))
  have c1 := rat_div_mul_cancel (a := 1 + eraBoundary (r + 1)) h1r_ne
  have c2 := rat_div_mul_cancel (a := 4 * (3 : ℚ) ^ r) hsq_ne
  have hpow1 : (3 : ℚ) ^ (r + 1) = 3 * (3 : ℚ) ^ r := pow_succ' 3 r
  have hpow2 : (3 : ℚ) ^ (r + 2) = 9 * (3 : ℚ) ^ r := by rw [pow_succ', pow_succ']; ring
  calc ((1 + eraBoundary (r + 1)) / (1 + eraBoundary r)) *
          ((1 + eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1) * (3 * ((3 : ℚ) ^ (r + 1) + 1) ^ 2)))
      = (((1 + eraBoundary (r + 1)) / (1 + eraBoundary r)) * (1 + eraBoundary r)) *
          (3 * ((3 : ℚ) ^ r + 1) * (3 * ((3 : ℚ) ^ (r + 1) + 1) ^ 2)) := by ring
    _ = ((1 + eraBoundary (r + 1)) * (3 * ((3 : ℚ) ^ (r + 1) + 1))) *
          (3 * ((3 : ℚ) ^ r + 1) * ((3 : ℚ) ^ (r + 1) + 1)) := by rw [c1]; ring
    _ = 2 * ((3 : ℚ) ^ (r + 2) + 1) *
          (3 * ((3 : ℚ) ^ r + 1) * ((3 : ℚ) ^ (r + 1) + 1)) := by rw [hb1]
    _ = 2 * ((3 : ℚ) ^ (r + 1) + 1) * 3 *
          (((3 : ℚ) ^ (r + 1) + 1) ^ 2 + 4 * (3 : ℚ) ^ r) := by rw [hpow1, hpow2]; ring
    _ = ((1 + eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1))) * 3 *
          (((3 : ℚ) ^ (r + 1) + 1) ^ 2 +
            (4 * (3 : ℚ) ^ r / ((3 : ℚ) ^ (r + 1) + 1) ^ 2) * ((3 : ℚ) ^ (r + 1) + 1) ^ 2) := by
        rw [hb0, c2]
    _ = (1 + 4 * (3 : ℚ) ^ r / ((3 : ℚ) ^ (r + 1) + 1) ^ 2) *
          ((1 + eraBoundary r) * (3 * ((3 : ℚ) ^ r + 1) * (3 * ((3 : ℚ) ^ (r + 1) + 1) ^ 2))) := by
        ring

theorem eraCylinder_telescoping_limit_gap (N : ℕ) :
    (3 / 2 : ℚ) - gaussRatio (eraBoundary 0) (eraBoundary N) =
      3 / ((3 : ℚ) ^ (N + 1) + 3) := by
  have hp := rat_pow3_pos N
  have hpow : (3 : ℚ) ^ (N + 1) = 3 * (3 : ℚ) ^ N := pow_succ' 3 N
  have hbN : (1 + eraBoundary N) * (3 * ((3 : ℚ) ^ N + 1)) = 2 * ((3 : ℚ) ^ (N + 1) + 1) := by
    have hm := eraBoundary_mul_den N
    calc (1 + eraBoundary N) * (3 * ((3 : ℚ) ^ N + 1))
        = 3 * ((3 : ℚ) ^ N + 1) + eraBoundary N * (3 * ((3 : ℚ) ^ N + 1)) := by ring
      _ = 3 * ((3 : ℚ) ^ N + 1) + ((3 : ℚ) ^ (N + 1) - 1) := by rw [hm]
      _ = 2 * ((3 : ℚ) ^ (N + 1) + 1) := by rw [hpow]; ring
  unfold gaussRatio
  rw [eraBoundary_zero]
  have hden1 : (1 + (1 / 3 : ℚ)) ≠ 0 := by linarith
  have hden2 : ((3 : ℚ) ^ (N + 1) + 3) ≠ 0 := by linarith
  apply mul_right_cancel₀ (mul_ne_zero (show (2 : ℚ) ≠ 0 by linarith) (mul_ne_zero hden1 hden2))
  have c2 := rat_div_mul_cancel (a := (3 : ℚ)) (show (2 : ℚ) ≠ 0 by linarith)
  have c1 := rat_div_mul_cancel (a := 1 + eraBoundary N) hden1
  have c3 := rat_div_mul_cancel (a := (3 : ℚ)) hden2
  have heq_den : (3 : ℚ) ^ (N + 1) + 3 = 3 * ((3 : ℚ) ^ N + 1) := by rw [hpow]; ring
  calc ((3 / 2 : ℚ) - (1 + eraBoundary N) / (1 + 1 / 3)) *
          (2 * ((1 + 1 / 3) * ((3 : ℚ) ^ (N + 1) + 3)))
      = ((3 / 2 : ℚ) * 2) * (1 + 1 / 3) * ((3 : ℚ) ^ (N + 1) + 3) -
          (((1 + eraBoundary N) / (1 + 1 / 3)) * (1 + 1 / 3)) * 2 *
            (3 * ((3 : ℚ) ^ N + 1)) := by rw [heq_den]; ring
    _ = 3 * (4 / 3 : ℚ) * ((3 : ℚ) ^ (N + 1) + 3) -
          2 * ((1 + eraBoundary N) * (3 * ((3 : ℚ) ^ N + 1))) := by
        rw [c2, c1]; ring
    _ = 4 * ((3 : ℚ) ^ (N + 1) + 3) - 2 * (2 * ((3 : ℚ) ^ (N + 1) + 1)) := by rw [hbN]; ring
    _ = 3 * (2 * (1 + 1 / 3)) := by ring
    _ = ((3 / ((3 : ℚ) ^ (N + 1) + 3)) * ((3 : ℚ) ^ (N + 1) + 3)) *
          (2 * (1 + 1 / 3)) := by rw [c3]
    _ = (3 / ((3 : ℚ) ^ (N + 1) + 3)) *
          (2 * ((1 + 1 / 3) * ((3 : ℚ) ^ (N + 1) + 3))) := by ring

end Holdout623
