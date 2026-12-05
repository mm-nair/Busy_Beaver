import BusyBeaver.Calculi.Excursion
import BusyBeaver.BB6.Accelerations.FixedArityReduction.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

namespace Holdout623

open BusyBeaver
open BusyBeaver.Excursion
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- **Lemma (`LEM-EVALA-PARITY`)**:
Whenever `a + k` is odd and `evalA a k m = some p`, the output satisfies `p.1 % 2 = p.2.1 % 2`
(across all cases, including the `a = 0, k % 3 = 1` underflow branch). -/
theorem evalA_parity (a : ℕ) : ∀ (k m a' b' d' : ℕ),
    (a + k) % 2 = 1 → evalA a k m = some (a', b', d') → a' % 2 = b' % 2 := by
  induction a with
  | zero =>
    intro k m a' b' d' hpar hev
    rw [evalA] at hev
    simp only [↓reduceIte] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
  | succ a ih =>
    intro k m a' b' d' hpar hev
    rw [evalA] at hev
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
    · exact ih (k / 3) (m + 2 * (k / 3) + 3) a' b' d' (by omega) hev

/-- Upper bound `b' ≤ k / 3` on the second component of `evalA`. -/
theorem evalA_b_le_div3 (a : ℕ) : ∀ (k m a' b' d' : ℕ),
    evalA a k m = some (a', b', d') → b' ≤ k / 3 := by
  induction a with
  | zero =>
    intro k m a' b' d' hev
    rw [evalA] at hev
    simp only [↓reduceIte] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
  | succ a ih =>
    intro k m a' b' d' hev
    rw [evalA] at hev
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      omega
    · have hle := ih (k / 3) (m + 2 * (k / 3) + 3) a' b' d' hev
      omega

/-- **Lemma (`LEM-DRAINB-EVEN`)**:
Whenever `a % 2 = b % 2` and `drainB a b d = some (.D a' d')`, the output `a'` is even. -/
theorem drainB_even (b : ℕ) : ∀ (a d a' d' : ℕ),
    a % 2 = b % 2 → drainB a b d = some (.D a' d') → a' % 2 = 0 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d a' d' hpar hdr
    rw [drainB] at hdr
    split_ifs at hdr with hb0
    · injection hdr with hs
      cases hs
      omega
    · rcases hev : evalA a (b - 1) (d + 2 * b + 3) with _ | ⟨a₁, b₁, d₁⟩
      · rw [hev] at hdr
        cases hdr
      · rw [hev, Option.bind_some] at hdr
        dsimp only at hdr
        split_ifs at hdr with hlt
        have hp_par := evalA_parity a (b - 1) (d + 2 * b + 3) a₁ b₁ d₁ (by omega) hev
        exact ih b₁ hlt a₁ d₁ a' d' hp_par hdr

/-- Explicit closed form of branch `B1` (`a = 0`, `d` odd): `drainB (d + 1) 2 2 = some (.D (d - 1) 14)`. -/
theorem drainB_odd_two {d : ℕ} (hd : d % 2 = 1) :
    drainB (d + 1) 2 2 = some (.D (d - 1) 14) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  rw [drainB]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hev1 : evalA (2 * k + 2) 1 9 = evalA (2 * k + 1) 0 12 := by
    rw [evalA]
    simp
  have hev2 : evalA (2 * k + 1) 0 12 = some (2 * k, 0, 14) := by
    rw [evalA]
    simp
  rw [hev1, hev2, Option.bind_some]
  simp only [Nat.zero_lt_succ, ↓reduceIte]
  rw [drainB]
  simp

/-- `highLevelNext` preserves evenness of `a`. -/
theorem highLevelNext_preserves_even {a d a' d' : ℕ}
    (ha : a % 2 = 0) (hnext : highLevelNext (.D a d) = some (.D a' d')) :
    a' % 2 = 0 := by
  dsimp [highLevelNext] at hnext
  have ha_odd : ¬ (a % 2 = 1) := by omega
  simp only [ha_odd, ↓reduceIte] at hnext
  split_ifs at hnext with h1 h2 h3 h4 h5 h6
  · exact drainB_even 2 (d + 1) 2 a' d' (by omega) hnext
  · injection hnext with hs
    cases hs
    omega
  · exact drainB_even (d + 3) (a - d - 5) 5 a' d' (by omega) hnext
  · exact drainB_even (d + 2) (a - d - 2) 2 a' d' (by omega) hnext
  · exact drainB_even a 0 2 a' d' (by omega) hnext
  · exact drainB_even (a - 1) (d + 4 - a) 3 a' d' (by omega) hnext
  · rcases hev : evalA (d + 1 - a) a (2 * a + 5) with _ | ⟨a₁, b₁, d₁⟩
    · rw [hev] at hnext
      cases hnext
    · rw [hev, Option.bind_some] at hnext
      have hp_par := evalA_parity (d + 1 - a) a (2 * a + 5) a₁ b₁ d₁ (by omega) hev
      exact drainB_even b₁ a₁ d₁ a' d' hp_par hnext

private theorem iterate_bind_highLevel_none (n : ℕ) :
    (Option.bind · highLevelNext)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Option.bind_none, ih]

theorem highLevel_reachesIn_even : ∀ {n : ℕ} {a₁ d₁ a₂ d₂ : ℕ},
    a₁ % 2 = 0 →
    CollatzReachesIn highLevelNext n (.D a₁ d₁) (.D a₂ d₂) →
    a₂ % 2 = 0
  | 0, _, _, _, _, ha, h => by
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at h
    injection h with ha_eq _
    omega
  | n + 1, a₁, d₁, a₂, d₂, ha, h => by
    unfold CollatzReachesIn at h
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hnext : highLevelNext (.D a₁ d₁) with _ | ⟨a', d'⟩
    · rw [hnext, iterate_bind_highLevel_none] at h
      cases h
    · rw [hnext] at h
      exact highLevel_reachesIn_even (highLevelNext_preserves_even ha hnext) h

/-- **Theorem (`THM-PARITY-A`)**:
Every state `.D a d` reachable from `highLevelStart = .D 0 7` under `highLevelNext` has `a` even. -/
theorem highLevel_reachable_a_even {a d : ℕ}
    (h : CollatzReachesStar highLevelNext highLevelStart (.D a d)) :
    a % 2 = 0 := by
  rcases h with ⟨n, hn⟩
  exact highLevel_reachesIn_even (by decide) hn

/-! ## Single-Exit-Gate Half-Coordinate Acceleration (`EvenState`) -/

/-- Half-coordinate state space `EvenState` representing `D(2 * x, d)`. -/
inductive EvenState where
  | D (x d : ℕ)
  deriving DecidableEq, Repr

/-- Start state `D(2 * 0, 7) = D(0, 7)`. -/
def evenStart : EvenState := .D 0 7

/-- Canonical embedding of `EvenState` into `HighLevelState`. -/
def evenToHigh : EvenState → HighLevelState
  | .D x d => .D (2 * x) d

/-- Configuration encoding of `EvenState` on the raw 6-state Turing machine `target`. -/
def evenEncode (s : EvenState) : Cfg (Fin 2) (Fin 6) :=
  highLevelEncode (evenToHigh s)

/-- Projection of `drainB` output onto `EvenState`. -/
def drainBEven (a b d : ℕ) : Option EvenState :=
  (drainB a b d).map fun | .D a' d' => .D (a' / 2) d'

/-- Canonical 5-branch high-level transition function on `EvenState`:
- Base odd boundary (`x = 0, d` odd): `(0, 2k + 1) ↦ (k, 14)`.
- Four uniform `drainBEven` cones (2 cascades with even `(α, β)` and 2 turnarounds with odd `(α, β)`),
  covering `x = 0` for even `d` automatically via `drainBEven (d + 1) 1 0 = some (.D (d / 2) 7)`.
- Halt Type I (`a % 2 = 1`) is completely eliminated. -/
def evenNext : EvenState → Option EvenState
  | .D x d =>
    if x = 0 ∧ d % 2 = 1 then
      some (.D ((d - 1) / 2) 14)
    else if d % 2 = 1 ∧ 2 * x ≥ d + 5 then
      drainBEven (2 * x - d - 5) (d + 3) 5
    else if d % 2 = 1 then
      drainBEven (d + 4 - 2 * x) (2 * x - 1) 3
    else if 2 * x ≥ d + 2 then
      drainBEven (2 * x - d - 2) (d + 2) 2
    else
      drainBEven (d + 1 - 2 * x) (2 * x + 1) 0

/-- Clean unfolding equation for `drainB a (b + 1) d`, eliminating the internal termination guard
via `evalA_b_le_div3`. -/
theorem drainB_succ (a b d : ℕ) :
    drainB a (b + 1) d =
      (evalA a b (d + 2 * b + 5)).bind fun p => drainB p.1 p.2.1 p.2.2 := by
  rw [drainB]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hmul : d + 2 * (b + 1) + 3 = d + 2 * b + 5 := by omega
  rw [hmul]
  rcases hev : evalA a b (d + 2 * b + 5) with _ | ⟨a₁, b₁, d₁⟩
  · rfl
  · simp only [Option.bind_some]
    have hle := evalA_b_le_div3 a b (d + 2 * b + 5) a₁ b₁ d₁ hev
    have hlt : b₁ < b + 1 := by omega
    simp only [hlt, ↓reduceIte]

/-- Explicit closed form of `drainB (d + 1) 1 0` (used at `x = 0` for even `d`). -/
theorem drainB_succ_one_zero (d : ℕ) :
    drainB (d + 1) 1 0 = some (.D d 7) := by
  rw [drainB_succ (d + 1) 0 0]
  have hev : evalA (d + 1) 0 (0 + 2 * 0 + 5) = some (d, 0, 7) := by
    rw [evalA]
    simp
  rw [hev, Option.bind_some, drainB]
  simp

private theorem drainBEven_map_evenToHigh {a b d : ℕ} (hpar : a % 2 = b % 2) :
    (drainBEven a b d).map evenToHigh = drainB a b d := by
  unfold drainBEven
  rcases hdr : drainB a b d with _ | ⟨a', d'⟩
  · rfl
  · simp only [Option.map_some, evenToHigh]
    have ha' := drainB_even b a d a' d' hpar hdr
    congr 2
    omega

/-- Exact step-for-step commutation between `evenNext` and `highLevelNext`. -/
theorem evenNext_commutes (s : EvenState) :
    (evenNext s).map evenToHigh = highLevelNext (evenToHigh s) := by
  rcases s with ⟨x, d⟩
  dsimp [evenNext, highLevelNext, evenToHigh]
  split_ifs <;> try (exfalso; omega)
  · rw [drainB_odd_two (by omega)]
    simp only [Option.map_some, evenToHigh]
    congr 2
    omega
  · exact drainBEven_map_evenToHigh (by omega)
  · exact drainBEven_map_evenToHigh (by omega)
  · exact drainBEven_map_evenToHigh (by omega)
  · rw [drainBEven_map_evenToHigh (by omega)]
    congr 1 <;> omega
  · rw [drainBEven_map_evenToHigh (by omega)]
    have hx0 : 2 * x = 0 := by omega
    rw [hx0]
    exact drainB_succ_one_zero d
  · rw [drainBEven_map_evenToHigh (by omega), drainB_succ]
    congr 2
    omega

/-- **Theorem (`THM-EVEN-REDUCTION`)**:
`evenStart`, `evenEncode`, and `evenNext` form a valid, single-exit-gate Collatz-like acceleration
of holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`). -/
theorem is_valid_even_acceleration :
    IsValidAcceleration target evenStart evenEncode evenNext := by
  refine is_valid_highLevel_acceleration.of_collatz (embed := evenToHigh)
    (CollatzReachesStar.refl highLevelNext highLevelStart) ?_
  intro s
  have hcomm := evenNext_commutes s
  rcases hn : evenNext s with _ | s'
  · rw [hn, Option.map_none] at hcomm
    exact CollatzStepsTo.of_eq hcomm.symm
  · rw [hn, Option.map_some] at hcomm
    exact CollatzStepsTo.of_eq hcomm.symm

/-- Constructive halting equivalence for `evenNext`. -/
theorem isHalt_iff_even_acceleration :
    IsHalt target ↔ CollatzHalts evenNext evenStart :=
  IsValidAcceleration.isHalt_iff_constructive is_valid_even_acceleration

/-- Constructive non-halting equivalence for `evenNext`. -/
theorem isDoesNotHalt_iff_even_acceleration :
    IsDoesNotHalt target ↔ ¬ CollatzHalts evenNext evenStart :=
  IsValidAcceleration.isDoesNotHalt_iff is_valid_even_acceleration

/-! ## Kernel-Reducible Structural Evaluator for `evenNext` -/

/-- Structurally recursive version of `evalA` (avoids `WellFounded.fix` so the Lean kernel can
reduce concrete evaluations via `decide`). -/
def evalAStruct : ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, k, m =>
    if k % 3 = 2 then some (1, k / 3, m)
    else if k % 3 = 0 then none
    else some (0, k / 3, m)
  | a + 1, k, m =>
    if k % 3 = 2 then some (a + 2, k / 3, m)
    else if k % 3 = 0 then some (a, k / 3, m + 2)
    else evalAStruct a (k / 3) (m + 2 * (k / 3) + 3)

theorem evalAStruct_eq_evalA : ∀ a k m, evalAStruct a k m = evalA a k m
  | 0, k, m => by
    rw [evalAStruct, evalA]
    simp
  | a + 1, k, m => by
    rw [evalAStruct, evalA]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> simp [evalAStruct_eq_evalA a]

/-- Fuel-bounded structurally recursive version of `drainB`. Since `b` strictly decreases at each
step, `fuel = b` always suffices. -/
def drainBFuel : ℕ → ℕ → ℕ → ℕ → Option HighLevelState
  | 0, a, _, d => some (.D a d)
  | fuel + 1, a, b, d =>
    match b with
    | 0 => some (.D a d)
    | b' + 1 =>
      match evalAStruct a b' (d + 2 * b' + 5) with
      | none => none
      | some (a₁, b₁, d₁) => drainBFuel fuel a₁ b₁ d₁

theorem drainBFuel_eq_drainB : ∀ fuel a b d, b ≤ fuel → drainBFuel fuel a b d = drainB a b d
  | 0, a, b, d, hle => by
    have hb0 : b = 0 := by omega
    subst hb0
    rw [drainBFuel, drainB]
    simp
  | fuel + 1, a, 0, d, _ => by
    rw [drainBFuel, drainB]
    simp
  | fuel + 1, a, b' + 1, d, hle => by
    rw [drainBFuel, drainB_succ, evalAStruct_eq_evalA]
    rcases hev : evalA a b' (d + 2 * b' + 5) with _ | ⟨a₁, b₁, d₁⟩
    · rfl
    · simp only [Option.bind_some]
      have hdiv := evalA_b_le_div3 a b' (d + 2 * b' + 5) a₁ b₁ d₁ hev
      exact drainBFuel_eq_drainB fuel a₁ b₁ d₁ (by omega)

/-- Structurally recursive `drainBEven` for kernel evaluation. -/
def drainBEvenExec (a b d : ℕ) : Option EvenState :=
  (drainBFuel b a b d).map fun | .D a' d' => .D (a' / 2) d'

theorem drainBEvenExec_eq (a b d : ℕ) : drainBEvenExec a b d = drainBEven a b d := by
  unfold drainBEvenExec drainBEven
  rw [drainBFuel_eq_drainB b a b d (Nat.le_refl b)]

/-- Kernel-reducible twin of `evenNext` (definitionally free of `WellFounded.fix`). -/
def evenNextExec : EvenState → Option EvenState
  | .D x d =>
    if x = 0 ∧ d % 2 = 1 then
      some (.D ((d - 1) / 2) 14)
    else if d % 2 = 1 ∧ 2 * x ≥ d + 5 then
      drainBEvenExec (2 * x - d - 5) (d + 3) 5
    else if d % 2 = 1 then
      drainBEvenExec (d + 4 - 2 * x) (2 * x - 1) 3
    else if 2 * x ≥ d + 2 then
      drainBEvenExec (2 * x - d - 2) (d + 2) 2
    else
      drainBEvenExec (d + 1 - 2 * x) (2 * x + 1) 0

theorem evenNextExec_eq (s : EvenState) : evenNextExec s = evenNext s := by
  rcases s with ⟨x, d⟩
  dsimp [evenNextExec, evenNext]
  split_ifs <;> simp [drainBEvenExec_eq]

/-- Explicit genuine even-sector 2-step halting witness `.D 0 12` (`D(0, 12) → D(12, 7) → Halt`),
contrasting with the unreachable odd-`a` witnesses in upstream `HardnessEvidence.lean`. -/
theorem evenNext_halt_two_steps_witness :
    evenNext (.D 0 12) = some (.D 6 7) ∧ evenNext (.D 6 7) = none := by
  rw [← evenNextExec_eq (.D 0 12), ← evenNextExec_eq (.D 6 7)]
  decide

end Holdout623
