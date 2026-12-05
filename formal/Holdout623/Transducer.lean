import Holdout623.Parity
import Holdout623.Shield
import Holdout623.Lyapunov

/-!
# Skew-Linear Transducer Decomposition & Autonomous Regime Laws

This module proves that away from the logarithmic underflow/halting strip `2 * b > 3 ^ (a + 1)`,
the 2-counter accelerated dynamics of Holdout #623 (and Sibling #568) decompose into decoupled
1-counter autonomous maps with exact mass and parity conservation:

1. **Universal `d`-Translation Covariance (`drainB_d_add`, `drainB_eq_none_iff_zero`)**:
   Across *all* `(a, b, d) ∈ ℕ³` (including underflowing and halting configurations), the third
   parameter `d` is a pure additive accumulator: shifting `d ↦ d + δ` shifts the output `d' ↦ d' + δ`
   and has zero effect on halting (`drainB a b d = none ↔ drainB a b 0 = none`).
2. **Exact Non-Underflowing Skew-Linear Law (`drainB_shift_a`)**:
   Whenever `a % 2 = b % 2` and `2 * b ≤ 3 ^ (a + 1)`, `drainB a b d` neither halts nor underflows
   on any internal step: there exist `a', d', L : ℕ` such that
   - `2 * a' + d' = 2 * a + 3 * b + d + 2 * L` (exact mass identity, zero `-1` underflow defect),
   - `a' % 2 = 0` and `d' % 2 = (b + d) % 2` (exact output parity law), and
   - for **every** `s : ℕ`, `drainB (a + s) b d = some (.D (a' + s) d')` (`a`-shift covariance and
     complete independence of `d'` from `a`).
3. **Autonomous Cascade & Turnaround Corollaries on `EvenState`**:
   - **Cascade (`evenNext_cascade_even_shift`, `evenNext_cascade_odd_shift`)**: in the shielded
     cascade cone, `x ↦ x + t` translates `x' ↦ x' + t`, leaves `d'` completely invariant (making
     `d ↦ d'` an autonomous 1-variable recurrence!), and preserves `d % 2` (`d' % 2 = d % 2`).
   - **Turnaround (`evenNext_turnaround_even_shift`, `evenNext_turnaround_odd_shift`)**: in the
     shielded turnaround cone, `d ↦ d + 2 * t` translates `x' ↦ x' + t`, leaves `d'` completely
     invariant (determined solely by `(x, d % 2)`), and flips `d % 2` (`d' % 2 = 1 - d % 2`).
-/

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-! ## 1. Universal `d`-Translation Covariance -/

/-- Universal `m`-additivity of `evalA` across all branches (including halting and underflow). -/
theorem evalA_m_add (a : ℕ) : ∀ (k m δ : ℕ),
    evalA a k (m + δ) = (evalA a k m).map (fun (a', b', d') => (a', b', d' + δ)) := by
  intro k m δ
  rw [← evalAStruct_eq_evalA, ← evalAStruct_eq_evalA]
  induction a generalizing k m with
  | zero =>
    dsimp [evalAStruct]
    split_ifs <;> simp
  | succ a ih =>
    dsimp [evalAStruct]
    split_ifs with h2 h0
    · simp
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      omega
    · have hm_eq : m + δ + 2 * (k / 3) + 3 = (m + 2 * (k / 3) + 3) + δ := by omega
      rw [hm_eq]
      exact ih (k / 3) (m + 2 * (k / 3) + 3)

/-- **Theorem (`THM-DRAINB-D-AFFINE`)**:
`drainB` is universally translation-covariant in its third argument `d`. -/
theorem drainB_d_add (b : ℕ) : ∀ (a d δ : ℕ),
    drainB a b (d + δ) = (drainB a b d).map (fun | .D a' d' => .D a' (d' + δ)) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d δ
    rw [drainB, drainB]
    split_ifs with hb0
    · simp
    · have hd_eq : d + δ + 2 * b + 3 = (d + 2 * b + 3) + δ := by omega
      rw [hd_eq, evalA_m_add a (b - 1) (d + 2 * b + 3) δ]
      rcases hev : evalA a (b - 1) (d + 2 * b + 3) with _ | ⟨a₁, b₁, d₁⟩
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        have hdiv := evalA_b_le_div3 a (b - 1) (d + 2 * b + 3) a₁ b₁ d₁ hev
        have hlt : b₁ < b := by omega
        simp only [hlt, ↓reduceIte]
        exact ih b₁ hlt a₁ d₁ δ

/-- Halting of `drainB a b d` is completely independent of `d`. -/
theorem drainB_eq_none_iff_zero (a b d : ℕ) :
    drainB a b d = none ↔ drainB a b 0 = none := by
  have h := drainB_d_add b a 0 d
  rw [Nat.zero_add] at h
  rw [h]
  cases drainB a b 0 <;> simp

/-! ## 2. Exact Non-Underflowing Skew-Linear Law -/

/-- Whenever `(a + k) % 2 = 1` and `2 * k + 1 < 3 ^ (a + 1)`, `evalA a k m` never reaches `a = 0`
at a `0`- or `1`-digit, so it returns `some (a', b', d')` with exact mass equality
`2 * a' + 3 * b' + d' = 2 * a + k + m` and exact `a`-shift covariance for every `s : ℕ`. -/
theorem evalA_shift_a (a : ℕ) : ∀ (k m : ℕ),
    (a + k) % 2 = 1 →
    2 * k + 1 < 3 ^ (a + 1) →
    ∃ a' b' d',
      evalA a k m = some (a', b', d') ∧
      2 * a' + 3 * b' + d' = 2 * a + k + m ∧
      ∀ s : ℕ, evalA (a + s) k m = some (a' + s, b', d') := by
  induction a with
  | zero =>
    intro k m hpar hlt
    simp only [Nat.zero_add, pow_one] at hpar hlt
    omega
  | succ a ih =>
    intro k m hpar hlt
    have heval : ∀ t : ℕ, evalA (a + 1 + t) k m =
        if k % 3 = 2 then some (a + 2 + t, k / 3, m)
        else if k % 3 = 0 then some (a + t, k / 3, m + 2)
        else evalA (a + t) (k / 3) (m + 2 * (k / 3) + 3) := by
      intro t
      rw [evalA]
      have hne : ¬ (a + 1 + t = 0) := by omega
      have hsub : a + 1 + t - 1 = a + t := by omega
      simp only [hne, ↓reduceIte, hsub]
      split_ifs with h2 h0
      · simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega
      · rfl
      · rfl
    have heval0 := heval 0
    simp only [Nat.add_zero] at heval0
    by_cases h2 : k % 3 = 2
    · refine ⟨a + 2, k / 3, m, ?_, by omega, ?_⟩
      · rw [heval0]; simp [h2]
      · intro s; rw [heval s]; simp [h2]
    · by_cases h0 : k % 3 = 0
      · refine ⟨a, k / 3, m + 2, ?_, by omega, ?_⟩
        · rw [heval0]; simp [h0]
        · intro s; rw [heval s]; simp [h0]
      · have hk1 : k % 3 = 1 := by omega
        have hpar' : (a + k / 3) % 2 = 1 := by omega
        have hlt' : 2 * (k / 3) + 1 < 3 ^ (a + 1) := by
          rw [pow_succ'] at hlt
          omega
        obtain ⟨a', b', d', hev', hmass', hshift'⟩ :=
          ih (k / 3) (m + 2 * (k / 3) + 3) hpar' hlt'
        refine ⟨a', b', d', ?_, by omega, ?_⟩
        · rw [heval0]; simp [h2, h0, hev']
        · intro s; rw [heval s]; simp [h2, h0, hshift' s]

/-- **Theorem (`THM-SKEW-LINEAR-DECOMPOSITION`)**:
Whenever `a % 2 = b % 2` and `2 * b ≤ 3 ^ (a + 1)`, `drainB a b d` terminates without halting or
underflow at `some (.D a' d')` satisfying:
1. Exact mass conservation `2 * a' + d' = 2 * a + 3 * b + d + 2 * L` for some step count `L : ℕ`,
2. Exact output parities `a' % 2 = 0` and `d' % 2 = (b + d) % 2`, and
3. Exact `a`-translation covariance `drainB (a + s) b d = some (.D (a' + s) d')` for all `s : ℕ`
   (in particular, `d'` is completely independent of `a` above the threshold). -/
theorem drainB_shift_a (b : ℕ) : ∀ (a d : ℕ),
    a % 2 = b % 2 →
    2 * b ≤ 3 ^ (a + 1) →
    ∃ a' d' L,
      drainB a b d = some (.D a' d') ∧
      2 * a' + d' = 2 * a + 3 * b + d + 2 * L ∧
      a' % 2 = 0 ∧
      d' % 2 = (b + d) % 2 ∧
      ∀ s : ℕ, drainB (a + s) b d = some (.D (a' + s) d') := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d hpar hbound
    rcases eq_or_ne b 0 with rfl | hb_pos
    · refine ⟨a, d, 0, ?_, by omega, by omega, by omega, ?_⟩
      · rw [drainB]; simp
      · intro s; rw [drainB]; simp
    · have hpar_ev : (a + (b - 1)) % 2 = 1 := by omega
      have hlt_ev : 2 * (b - 1) + 1 < 3 ^ (a + 1) := by omega
      obtain ⟨a₁, b₁, d₁, hev, hmass₁, hshift₁⟩ :=
        evalA_shift_a a (b - 1) (d + 2 * b + 3) hpar_ev hlt_ev
      have hdiv := evalA_b_le_div3 a (b - 1) (d + 2 * b + 3) a₁ b₁ d₁ hev
      have hlt_b : b₁ < b := by omega
      have hpar₁ : a₁ % 2 = b₁ % 2 :=
        evalA_parity a (b - 1) (d + 2 * b + 3) a₁ b₁ d₁ (by omega) hev
      have hbound₁ : 2 * b₁ ≤ 3 ^ (a₁ + 1) := by
        rcases eq_or_ne b₁ 0 with rfl | hb₁_pos
        · have hp : 1 ≤ 3 ^ (a₁ + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
          omega
        · have htel := evalA_telescoping_bound a (b - 1) (d + 2 * b + 3) a₁ b₁ d₁ hev (by omega)
          have h2b : 2 * (b - 1) + 1 < 3 ^ (a + 1) := by omega
          have hprod : 3 ^ a * (2 * b₁ - 1) < 3 ^ a * 3 ^ (a₁ + 1) := by
            calc 3 ^ a * (2 * b₁ - 1)
                < 3 ^ a₁ * (2 * (b - 1) + 1) := htel
              _ < 3 ^ a₁ * 3 ^ (a + 1) :=
                  Nat.mul_lt_mul_of_pos_left h2b (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
              _ = 3 ^ a * 3 ^ (a₁ + 1) := by rw [pow_succ', pow_succ']; ring
          have hcancel := Nat.lt_of_mul_lt_mul_left hprod
          omega
      obtain ⟨a', d', L₁, hdr₁, hmass', ha'_even, _, hshift'⟩ :=
        ih b₁ hlt_b a₁ d₁ hpar₁ hbound₁
      have hdr_step : ∀ s : ℕ, drainB (a + s) b d = drainB (a₁ + s) b₁ d₁ := by
        intro s
        rw [drainB]
        simp only [hb_pos, ↓reduceIte, hshift₁ s, Option.bind_some]
        have hdiv_s := evalA_b_le_div3 (a + s) (b - 1) (d + 2 * b + 3) (a₁ + s) b₁ d₁ (hshift₁ s)
        have hlt_bs : b₁ < b := by omega
        simp [hlt_bs]
      have hdr0 : drainB a b d = some (.D a' d') := by
        have h0 := hdr_step 0
        simp only [Nat.add_zero] at h0
        rw [h0, hdr₁]
      have hmass_tot : 2 * a' + d' = 2 * a + 3 * b + d + 2 * (L₁ + 1) := by omega
      have hd'_par : d' % 2 = (b + d) % 2 := by omega
      refine ⟨a', d', L₁ + 1, hdr0, hmass_tot, ha'_even, hd'_par, ?_⟩
      intro s
      rw [hdr_step s, hshift' s]

/-! ## 3. Autonomous Cascade & Turnaround Corollaries on `EvenState` -/

/-- **Autonomous Even-`d` Cascade Law**:
When `d` is even, `2 * x ≥ d + 2`, and `2 * d + 4 ≤ 3 ^ (2 * x - d - 1)`, shifting `x ↦ x + t`
shifts `x' ↦ x' + t`, leaves `d'` invariant, and preserves `d' % 2 = 0`. -/
theorem evenNext_cascade_even_shift {x d : ℕ}
    (hd : d % 2 = 0) (hcas : 2 * x ≥ d + 2) (hsh : 2 * d + 4 ≤ 3 ^ (2 * x - d - 1)) :
    ∃ x' d',
      d' % 2 = 0 ∧
      ∀ t : ℕ, evenNext (.D (x + t) d) = some (.D (x' + t) d') := by
  have hbound : 2 * (d + 2) ≤ 3 ^ ((2 * x - d - 2) + 1) := by
    have heq : (2 * x - d - 2) + 1 = 2 * x - d - 1 := by omega
    rw [heq]; omega
  obtain ⟨a', d', _, _, _, ha'_even, hd'_par, hshift⟩ :=
    drainB_shift_a (d + 2) (2 * x - d - 2) 2 (by omega) hbound
  refine ⟨a' / 2, d', by omega, ?_⟩
  intro t
  have hd_odd2 : ¬ (d % 2 = 1) := by omega
  have hcas_t : 2 * (x + t) ≥ d + 2 := by omega
  dsimp [evenNext, drainBEven]
  simp only [hd_odd2, and_false, false_and, hcas_t, ↓reduceIte]
  have hsub : 2 * (x + t) - d - 2 = (2 * x - d - 2) + 2 * t := by omega
  rw [hsub, hshift (2 * t)]
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq, and_true]
  omega

/-- **Autonomous Odd-`d` Cascade Law**:
When `d` is odd, `2 * x ≥ d + 5`, and `2 * d + 6 ≤ 3 ^ (2 * x - d - 4)`, shifting `x ↦ x + t`
shifts `x' ↦ x' + t`, leaves `d'` invariant, and preserves `d' % 2 = 1`. -/
theorem evenNext_cascade_odd_shift {x d : ℕ}
    (hd : d % 2 = 1) (hcas : 2 * x ≥ d + 5) (hsh : 2 * d + 6 ≤ 3 ^ (2 * x - d - 4)) :
    ∃ x' d',
      d' % 2 = 1 ∧
      ∀ t : ℕ, evenNext (.D (x + t) d) = some (.D (x' + t) d') := by
  have hbound : 2 * (d + 3) ≤ 3 ^ ((2 * x - d - 5) + 1) := by
    have heq : (2 * x - d - 5) + 1 = 2 * x - d - 4 := by omega
    rw [heq]; omega
  obtain ⟨a', d', _, _, _, ha'_even, hd'_par, hshift⟩ :=
    drainB_shift_a (d + 3) (2 * x - d - 5) 5 (by omega) hbound
  refine ⟨a' / 2, d', by omega, ?_⟩
  intro t
  have hx0 : x + t ≠ 0 := by omega
  have hcas_t : 2 * (x + t) ≥ d + 5 := by omega
  dsimp [evenNext, drainBEven]
  simp only [hx0, hd, hcas_t, and_self, false_and, ↓reduceIte]
  have hsub : 2 * (x + t) - d - 5 = (2 * x - d - 5) + 2 * t := by omega
  rw [hsub, hshift (2 * t)]
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq, and_true]
  omega

/-- **Autonomous Even-`d` Turnaround Law**:
When `d` is even, `2 * x ≤ d`, and `4 * x + 2 ≤ 3 ^ (d + 2 - 2 * x)`, shifting `d ↦ d + 2 * t`
shifts `x' ↦ x' + t`, leaves `d'` invariant, and flips `d` to odd (`d' % 2 = 1`). -/
theorem evenNext_turnaround_even_shift {x d : ℕ}
    (hd : d % 2 = 0) (hturn : 2 * x ≤ d) (hsh : 4 * x + 2 ≤ 3 ^ (d + 2 - 2 * x)) :
    ∃ x' d',
      d' % 2 = 1 ∧
      ∀ t : ℕ, evenNext (.D x (d + 2 * t)) = some (.D (x' + t) d') := by
  have hbound : 2 * (2 * x + 1) ≤ 3 ^ ((d + 1 - 2 * x) + 1) := by
    have heq : (d + 1 - 2 * x) + 1 = d + 2 - 2 * x := by omega
    rw [heq]; omega
  obtain ⟨a', d', _, _, _, ha'_even, hd'_par, hshift⟩ :=
    drainB_shift_a (2 * x + 1) (d + 1 - 2 * x) 0 (by omega) hbound
  refine ⟨a' / 2, d', by omega, ?_⟩
  intro t
  have hd_odd2 : ¬ ((d + 2 * t) % 2 = 1) := by omega
  have hnot_cas : ¬ (2 * x ≥ d + 2 * t + 2) := by omega
  dsimp [evenNext, drainBEven]
  simp only [hd_odd2, and_false, false_and, hnot_cas, ↓reduceIte]
  have hsub : d + 2 * t + 1 - 2 * x = (d + 1 - 2 * x) + 2 * t := by omega
  rw [hsub, hshift (2 * t)]
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq, and_true]
  omega

/-- **Autonomous Odd-`d` Turnaround Law**:
When `d` is odd, `x ≥ 1`, `2 * x ≤ d + 3`, and `4 * x - 2 ≤ 3 ^ (d + 5 - 2 * x)`, shifting
`d ↦ d + 2 * t` shifts `x' ↦ x' + t`, leaves `d'` invariant, and flips `d` to even (`d' % 2 = 0`). -/
theorem evenNext_turnaround_odd_shift {x d : ℕ}
    (hd : d % 2 = 1) (hx : x ≥ 1) (hturn : 2 * x ≤ d + 3)
    (hsh : 4 * x - 2 ≤ 3 ^ (d + 5 - 2 * x)) :
    ∃ x' d',
      d' % 2 = 0 ∧
      ∀ t : ℕ, evenNext (.D x (d + 2 * t)) = some (.D (x' + t) d') := by
  have hbound : 2 * (2 * x - 1) ≤ 3 ^ ((d + 4 - 2 * x) + 1) := by
    have heq : (d + 4 - 2 * x) + 1 = d + 5 - 2 * x := by omega
    rw [heq]; omega
  obtain ⟨a', d', _, _, _, ha'_even, hd'_par, hshift⟩ :=
    drainB_shift_a (2 * x - 1) (d + 4 - 2 * x) 3 (by omega) hbound
  refine ⟨a' / 2, d', by omega, ?_⟩
  intro t
  have hx0 : x ≠ 0 := by omega
  have hd_t : (d + 2 * t) % 2 = 1 := by omega
  have hnot_cas : ¬ (2 * x ≥ d + 2 * t + 5) := by omega
  dsimp [evenNext, drainBEven]
  simp only [hx0, hd_t, hnot_cas, and_false, false_and, ↓reduceIte]
  have hsub : d + 2 * t + 4 - 2 * x = (d + 4 - 2 * x) + 2 * t := by omega
  rw [hsub, hshift (2 * t)]
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq, and_true]
  omega

end Holdout623
