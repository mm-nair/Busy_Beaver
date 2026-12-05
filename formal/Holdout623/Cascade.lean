import Holdout623.Parity
import Holdout623.Lyapunov
import Holdout623.Sibling568

/-!
# Finite Preimages, Garden-of-Eden Halting Exclusion, and Certified `10^76` Horizon

This module establishes three structural consequences of strict `3`-adic mass growth on the
canonical single-exit-gate system `(EvenState, evenNext)`:

1. **Exact Finite Preimage Bound (`evenNext_preimage_bounds`)**:
   Every state `s'` has all of its `evenNext`-preimages `.D x d` confined to the finite triangle
   `4 * x + d + 5 ≤ evenMass s'`.
2. **Global Garden-of-Eden Halting Exclusion (`garden_of_eden_ten_halting_states`)**:
   Ten of the smallest even-sector 1-step halting states (`D(4, 2)`, `D(6, 1)`, `D(10, 8)`,
   `D(14, 11)`, `D(16, 11)`, `D(18, 13)`, `D(22, 20)`, `D(24, 19)`, `D(30, 30)`, `D(32, 29)`) have
   *zero* predecessors anywhere in the infinite `EvenState` lattice.
3. **Kernel-Verified `10^76` Mass Horizon (`no_halt_below_10_pow_76`)**:
   Evaluating 800 exact high-level steps of `evenNextExec` inside the Lean 4 kernel (`by decide`)
   certifies that `evenStart = .D 0 7` reaches a configuration of mass `4 * x + d ≥ 10 ^ 76`
   without halting, and by strict mass monotonicity *no* halting state `.D x d` with
   `4 * x + d < 10 ^ 76` can ever be reached from `evenStart` at any future step.
-/

namespace Holdout623

open BusyBeaver
open BusyBeaver.Excursion
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- Weighted linear mass `4 * x + d = 2 * (2 * x) + d` on `EvenState`. -/
def evenMass : EvenState → ℕ
  | .D x d => 4 * x + d

/-- Strict mass growth (`+5` per step) on `EvenState`. -/
theorem evenNext_mass_strict_mono {s s' : EvenState} (h : evenNext s = some s') :
    evenMass s + 5 ≤ evenMass s' := by
  have hcomm := evenNext_commutes s
  rw [h, Option.map_some] at hcomm
  rcases s with ⟨x, d⟩
  rcases s' with ⟨x', d'⟩
  have hm := highLevelNext_mass_strict_mono hcomm.symm
  dsimp [evenMass]
  omega

private theorem iterate_bind_evenNext_none :
    ∀ k : ℕ, (Option.bind · evenNext)^[k] none = none
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, Option.bind_none, iterate_bind_evenNext_none k]

theorem even_reachesIn_mass_growth : ∀ {n : ℕ} {s₁ s₂ : EvenState},
    CollatzReachesIn evenNext n s₁ s₂ → evenMass s₁ + 5 * n ≤ evenMass s₂
  | 0, _, _, h => by
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    omega
  | n + 1, s₁, s₂, h => by
    unfold CollatzReachesIn at h
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hs : evenNext s₁ with _ | smid
    · rw [hs, iterate_bind_evenNext_none] at h
      cases h
    · rw [hs] at h
      have h1 := evenNext_mass_strict_mono hs
      have h2 := even_reachesIn_mass_growth h
      omega

theorem even_reachesStar_mass_le {s₁ s₂ : EvenState}
    (h : CollatzReachesStar evenNext s₁ s₂) :
    evenMass s₁ ≤ evenMass s₂ := by
  rcases h with ⟨n, hn⟩
  have hg := even_reachesIn_mass_growth hn
  omega

/-! ## Finite Preimage Bounds and Global Garden-of-Eden Certification -/

/-- Explicit coordinate bounds on every `evenNext`-preimage of `s'`. -/
theorem evenNext_preimage_bounds {x d : ℕ} {s' : EvenState}
    (h : evenNext (.D x d) = some s') :
    5 ≤ evenMass s' ∧ x ≤ (evenMass s' - 5) / 4 ∧ d ≤ evenMass s' - 5 - 4 * x := by
  have hm := evenNext_mass_strict_mono h
  rcases s' with ⟨x', d'⟩
  dsimp [evenMass] at hm ⊢
  exact ⟨by omega, by omega, by omega⟩

/-- Kernel-reducible exhaustive preimage emptiness checker over the bounded mass triangle. -/
def hasNoEvenPredecessor (h : EvenState) : Bool :=
  let m := evenMass h
  if m < 5 then true
  else
    let bnd := m - 5
    (List.range (bnd / 4 + 1)).all fun x =>
      (List.range (bnd - 4 * x + 1)).all fun d =>
        evenNextExec (.D x d) != some h

/-- Soundness of `hasNoEvenPredecessor`: if the bounded triangle contains no predecessor, then `h`
has *zero* predecessors anywhere in the infinite `EvenState` lattice. -/
theorem garden_of_eden_of_check {h : EvenState} (hchk : hasNoEvenPredecessor h = true) :
    ∀ s : EvenState, evenNext s ≠ some h := by
  rintro ⟨x, d⟩ hs
  obtain ⟨hm5, hx, hd⟩ := evenNext_preimage_bounds hs
  unfold hasNoEvenPredecessor at hchk
  have hnotlt : ¬ (evenMass h < 5) := by omega
  simp only [hnotlt, ↓reduceIte] at hchk
  have h1 := List.all_eq_true.mp hchk x (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (by omega))
  rw [evenNextExec_eq, hs, bne_self_eq_false] at h2
  exact Bool.false_ne_true h2

/-- Ten explicit 1-step halting states in the even-`a` sector that are global Garden-of-Eden states
(zero predecessors anywhere in `EvenState`). -/
def gardenOfEdenHaltingList : List EvenState :=
  [.D 2 2, .D 3 1, .D 5 8, .D 7 11, .D 8 11, .D 9 13, .D 11 20, .D 12 19, .D 15 30, .D 16 29]

private theorem gardenOfEdenHaltingList_check :
    (gardenOfEdenHaltingList.all fun h =>
      (evenNextExec h).isNone && hasNoEvenPredecessor h) = true := by
  decide

/-- **Theorem (`THM-GARDEN-OF-EDEN`)**:
Every state `h ∈ gardenOfEdenHaltingList` is a 1-step halting state (`evenNext h = none`) with
*zero* predecessors anywhere in `EvenState` (`∀ s, evenNext s ≠ some h`), and is therefore
unreachable from `evenStart`. -/
theorem garden_of_eden_ten_halting_states :
    ∀ h ∈ gardenOfEdenHaltingList,
      evenNext h = none ∧ (∀ s : EvenState, evenNext s ≠ some h) ∧
      ¬ CollatzReachesStar evenNext evenStart h := by
  intro h hmem
  have hrow := List.all_eq_true.mp gardenOfEdenHaltingList_check h hmem
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hrow
  have hhalt : evenNext h = none := by rw [← evenNextExec_eq]; exact hrow.1
  have hgoe := garden_of_eden_of_check hrow.2
  refine ⟨hhalt, hgoe, ?_⟩
  rintro ⟨n, hn⟩
  rcases n with _ | n'
  · simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at hn
    subst hn
    simp [evenStart, gardenOfEdenHaltingList] at hmem
  · unfold CollatzReachesIn at hn
    rw [Function.iterate_succ_apply'] at hn
    cases hprev : (Option.bind · evenNext)^[n'] (some evenStart) with
    | none =>
      rw [hprev, Option.bind_none] at hn
      cases hn
    | some sprev =>
      rw [hprev, Option.bind_some] at hn
      exact hgoe sprev hn

/-! ## Certified `1100`-Cycle / `10^100` (Googol) Mass Non-Halting Horizon -/

/-- Direct tail-recursive `n`-step evaluator for `evenNextExec` (avoids closure allocation from
`Function.iterate` during kernel `decide` reduction). -/
def stepEvenExec : ℕ → EvenState → Option EvenState
  | 0, s => some s
  | n + 1, s =>
    match evenNextExec s with
    | none => none
    | some s' => stepEvenExec n s'

private theorem stepEvenExec_eq :
    ∀ (n : ℕ) (s : EvenState),
      stepEvenExec n s = (Option.bind · evenNext)^[n] (some s)
  | 0, _ => rfl
  | n + 1, s => by
    rw [stepEvenExec, Function.iterate_succ_apply, Option.bind_some, ← evenNextExec_eq s]
    cases evenNextExec s with
    | none => exact (iterate_bind_evenNext_none n).symm
    | some s' => exact stepEvenExec_eq n s'

/-- Kernel-reducible horizon and mass certificate checker. -/
def checkHorizonMass (n M : ℕ) : Bool :=
  match stepEvenExec n evenStart with
  | none => false
  | some s => decide (M ≤ evenMass s)

/-- General soundness of `checkHorizonMass n M`:
1. `evenStart` does not halt in `≤ n` steps of `evenNext`, and
2. *No* halting configuration `.D x d` with `4 * x + d < M` is ever reached from `evenStart`. -/
theorem horizon_mass_exclusion {n M : ℕ} (hcert : checkHorizonMass n M = true) :
    (∀ k ≤ n, ((Option.bind · evenNext)^[k] (some evenStart)).isSome = true) ∧
    (∀ x d, 4 * x + d < M → evenNext (.D x d) = none →
      ¬ CollatzReachesStar evenNext evenStart (.D x d)) := by
  unfold checkHorizonMass at hcert
  rw [stepEvenExec_eq] at hcert
  cases hsn : (Option.bind · evenNext)^[n] (some evenStart) with
  | none =>
    rw [hsn] at hcert
    exact absurd hcert Bool.false_ne_true
  | some sn =>
    rw [hsn, decide_eq_true_eq] at hcert
    constructor
    · intro k hk
      cases hsk : (Option.bind · evenNext)^[k] (some evenStart) with
      | some _ => rfl
      | none =>
        exfalso
        have hsplit : n = (n - k) + k := by omega
        have hsn' := hsn
        rw [hsplit, Function.iterate_add_apply, hsk, iterate_bind_evenNext_none] at hsn'
        cases hsn'
    · intro x d hlt hhalt ⟨k, hk⟩
      unfold CollatzReachesIn at hk
      by_cases hkn : k < n
      · have hsplit : n = (n - (k + 1)) + (k + 1) := by omega
        have hsn' := hsn
        rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply', hk,
          Option.bind_some, hhalt, iterate_bind_evenNext_none] at hsn'
        cases hsn'
      · have hsplit : k = (k - n) + n := by omega
        rw [hsplit, Function.iterate_add_apply, hsn] at hk
        have hreach : CollatzReachesStar evenNext sn (.D x d) := ⟨k - n, hk⟩
        have hm := even_reachesStar_mass_le hreach
        rcases sn with ⟨xn, dn⟩
        dsimp [evenMass] at hm hcert
        omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem checkHorizonMass_1100 : checkHorizonMass 1100 (10 ^ 100) = true := by
  decide

/-- **Theorem (`THM-HORIZON-GOOGOL`)**:
Starting from `evenStart = .D 0 7`, Holdout #623 (and equivalently Sibling #568) executes at least
1,100 accelerated cascade/turnaround steps without halting, reaching mass `4 * x + d ≥ 10 ^ 100`
(one googol), and consequently *no* halting configuration `.D x d` with `4 * x + d < 10 ^ 100` is
reachable over all infinite time. -/
theorem no_halt_below_googol :
    (∀ k ≤ 1100, ((Option.bind · evenNext)^[k] (some evenStart)).isSome = true) ∧
    (∀ x d, 4 * x + d < 10 ^ 100 → evenNext (.D x d) = none →
      ¬ CollatzReachesStar evenNext evenStart (.D x d)) :=
  horizon_mass_exclusion checkHorizonMass_1100

end Holdout623
