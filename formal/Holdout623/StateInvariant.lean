import BusyBeaver.Calculi.Excursion
import BusyBeaver.BB6.Accelerations.FixedArityReduction.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

namespace Holdout623

open BusyBeaver
open BusyBeaver.Excursion
open BusyBeaver.SixState
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- Exact inductive parity-and-positivity invariant on the low-level accelerated `State` machine
for BB(6) holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`), starting from
`start = .D0 0 0 4`. -/
@[simp] def StateInv : State → Prop
  | .D0 a b d => d ≥ 1 ∧ (a + b) % 2 = 0
  | .D1 a b _ => (a + b) % 2 = 1
  | .H a b _ => a % 2 = 1 ∧ b % 2 = 1
  | .B a k b _ => (a + k + b) % 2 = 0
  | .A_pos a k q _ => (a + k + q) % 2 = 1
  | .A_zero a q _ => (a + q) % 2 = 1

private theorem iterate_bind_none (n : ℕ) :
    (Option.bind · next)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Option.bind_none, ih]

/-- `StateInv` holds at `start = .D0 0 0 4`. -/
theorem stateInv_start : StateInv start := by
  simp [start]

/-- `StateInv` is preserved across every transition of `next : State → Option State`. -/
theorem stateInv_step {s s' : State} (hs : StateInv s) (hnext : next s = some s') :
    StateInv s' := by
  match s with
  | .D1 0 0 d =>
    simp at hs
  | .D1 0 (b + 1) d =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .D1 (a + 1) b d =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .D0 a b 0 =>
    simp at hs
  | .D0 0 0 1 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp
  | .D0 (a + 1) 0 1 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .D0 a (b + 1) 1 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .D0 0 b 2 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .D0 (a + 1) b 2 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .D0 a b (d + 3) =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .H 0 b 0 =>
    simp at hs
  | .H (a + 1) b 0 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    split_ifs <;> omega
  | .H a b 1 =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .H 0 b (m + 2) =>
    simp at hs
  | .H 1 b 2 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .H 1 b 3 =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .H 1 b (m + 4) =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .H (a + 2) b (m + 2) =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .B a k (b + 1) d =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .B 0 0 0 d =>
    dsimp [next] at hnext
    injection hnext with hnext
    subst hnext
    simp
  | .B 1 0 0 d =>
    dsimp [next] at hnext
    cases hnext
  | .B 2 0 0 0 =>
    dsimp [next] at hnext
    injection hnext with hnext
    subst hnext
    simp
  | .B 2 0 0 (d + 1) =>
    dsimp [next] at hnext
    injection hnext with hnext
    subst hnext
    simp
  | .B (a + 3) 0 0 d =>
    dsimp [next] at hnext
    injection hnext with hnext
    subst hnext
    simp at hs ⊢
    omega
  | .B a (k + 1) 0 d =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .A_zero a q m =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .A_pos 0 0 q m =>
    simp [next] at hnext
  | .A_pos (a + 1) 0 0 m =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    split_ifs <;> omega
  | .A_pos (a + 1) 0 (q + 1) m =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    split_ifs <;> omega
  | .A_pos 0 1 q m =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .A_pos (a + 1) 1 q m =>
    simp only [next] at hnext
    injection hnext with hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .A_pos a 2 q m =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega
  | .A_pos a (k + 3) q m =>
    simp only [next, Option.some.injEq] at hnext
    subst hnext
    simp only [StateInv] at hs ⊢
    omega

/-- `StateInv` holds across arbitrary `n`-step `CollatzReachesIn` transitions. -/
theorem stateInv_reachesIn : ∀ {n : ℕ} {s₁ s₂ : State},
    StateInv s₁ → CollatzReachesIn next n s₁ s₂ → StateInv s₂
  | 0, _, _, hs, h => by
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at h
    rwa [← h]
  | n + 1, s₁, _, hs, h => by
    unfold CollatzReachesIn at h
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hnext : next s₁ with _ | s'
    · rw [hnext, iterate_bind_none] at h
      cases h
    · rw [hnext] at h
      exact stateInv_reachesIn (stateInv_step hs hnext) h

/-- Every `State` reachable from `start = .D0 0 0 4` satisfies `StateInv`. -/
theorem stateInv_reachable {s : State} (h : CollatzReachesStar next start s) : StateInv s := by
  rcases h with ⟨n, hn⟩
  exact stateInv_reachesIn stateInv_start hn

/-- Every reachable `H_mid` entry (`State.H a b m`) has odd `a` and odd `b` (proving unconditionally
the odd-`a_H` shield heuristic noted in `BusyBeaver.BB6.Hardness`). -/
theorem reachable_H_odd {a b m : ℕ} (h : CollatzReachesStar next start (.H a b m)) :
    a % 2 = 1 ∧ b % 2 = 1 :=
  stateInv_reachable h

/-- Classification of halting states satisfying `StateInv`: Halt Type I (`.H 0 _ _` and
`.B 1 0 0 _`) is impossible; only `.A_pos 0 0 (2*j + 1) m` (`A_rem 0 1 (2*j+1) m`) can halt! -/
theorem next_eq_none_of_stateInv {s : State} (hs : StateInv s) (hnone : next s = none) :
    ∃ j m : ℕ, s = .A_pos 0 0 (2 * j + 1) m := by
  match s with
  | .D1 0 0 d => simp [next] at hnone
  | .D1 0 (b + 1) d => simp [next] at hnone
  | .D1 (a + 1) b d => simp [next] at hnone
  | .D0 a b 0 => simp at hs
  | .D0 0 0 1 => simp [next] at hnone
  | .D0 (a + 1) 0 1 => simp [next] at hnone
  | .D0 a (b + 1) 1 => simp [next] at hnone
  | .D0 0 b 2 => simp [next] at hnone
  | .D0 (a + 1) b 2 => simp [next] at hnone
  | .D0 a b (d + 3) => simp [next] at hnone
  | .H 0 b 0 => simp at hs
  | .H (a + 1) b 0 => simp [next] at hnone
  | .H a b 1 => simp [next] at hnone
  | .H 0 b (m + 2) => simp at hs
  | .H 1 b 2 => simp [next] at hnone
  | .H 1 b 3 => simp [next] at hnone
  | .H 1 b (m + 4) => simp [next] at hnone
  | .H (a + 2) b (m + 2) => simp [next] at hnone
  | .B a k (b + 1) d => simp [next] at hnone
  | .B 0 0 0 d => simp [next] at hnone
  | .B 1 0 0 d => simp at hs
  | .B 2 0 0 0 => simp [next] at hnone
  | .B 2 0 0 (d + 1) => simp [next] at hnone
  | .B (a + 3) 0 0 d => simp [next] at hnone
  | .B a (k + 1) 0 d => simp [next] at hnone
  | .A_zero a q m => simp [next] at hnone
  | .A_pos 0 0 q m =>
    simp only [StateInv, Nat.zero_add] at hs
    exact ⟨q / 2, m, by congr 1; omega⟩
  | .A_pos (a + 1) 0 0 m => simp [next] at hnone
  | .A_pos (a + 1) 0 (q + 1) m => simp [next] at hnone
  | .A_pos 0 1 q m => simp [next] at hnone
  | .A_pos (a + 1) 1 q m => simp [next] at hnone
  | .A_pos a 2 q m => simp [next] at hnone
  | .A_pos a (k + 3) q m => simp [next] at hnone

private theorem iterate_eq_none_extract : ∀ {n : ℕ} {s₀ : State},
    ((Option.bind · next)^[n] (some s₀)).isNone →
    ∃ s, CollatzReachesStar next s₀ s ∧ next s = none
  | 0, _, h => by simp at h
  | n + 1, s₀, h => by
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hnext : next s₀ with _ | s₁
    · exact ⟨s₀, CollatzReachesStar.refl next s₀, hnext⟩
    · rw [hnext] at h
      obtain ⟨s, hreach, hsnone⟩ := iterate_eq_none_extract h
      exact ⟨s, CollatzReachesStar.head hnext hreach, hsnone⟩

private theorem reachesStar_encode_of_collatz : ∀ {n : ℕ} {s₁ s₂ : State},
    CollatzReachesIn next n s₁ s₂ → ReachesStar target (encode s₁) (encode s₂)
  | 0, _, _, h => by
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at h
    rw [← h]
  | n + 1, s₁, _, h => by
    unfold CollatzReachesIn at h
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hnext : next s₁ with _ | s'
    · rw [hnext, iterate_bind_none] at h
      cases h
    · rw [hnext] at h
      exact ReachesStar.trans
        (is_valid_acceleration.step_some s₁ s' hnext).to_star
        (reachesStar_encode_of_collatz h)

/-- **Machine-Level Theorem (`THM-MACHINE-HALT-ODD-A_REM`)**:
Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`) halts from the blank tape if and only if
its blank-tape trajectory reaches `A_rem 0 1 (2 * j + 1) m` for some `j, m : ℕ` (eliminating all
`H_mid` halts, `B_mid 1 1 0 d` halts, and all even-`q` `A_rem 0 1 (2 * j) m` halts!). -/
theorem isHalt_target_iff_reaches_odd_A_rem :
    IsHalt target ↔ ∃ j m : ℕ, ReachesStar target (init []) (A_rem 0 1 (2 * j + 1) m) := by
  constructor
  · intro hhalt
    have hcol : CollatzHalts next start :=
      (IsValidAcceleration.isHalt_iff_constructive is_valid_acceleration).mp hhalt
    rcases hcol with ⟨n, hn⟩
    obtain ⟨s, hreach, hsnone⟩ := iterate_eq_none_extract hn
    obtain ⟨j, m, rfl⟩ := next_eq_none_of_stateInv (stateInv_reachable hreach) hsnone
    rcases hreach with ⟨k, hk⟩
    have henc : ReachesStar target (init []) (encode (.A_pos 0 0 (2 * j + 1) m)) :=
      ReachesStar.trans is_valid_acceleration.init_reaches (reachesStar_encode_of_collatz hk)
    exact ⟨j, m, henc⟩
  · rintro ⟨j, m, hreach⟩
    obtain ⟨cfg', hcfg', hhalt⟩ :=
      is_valid_acceleration.step_none (.A_pos 0 0 (2 * j + 1) m) rfl
    exact ⟨cfg', ReachesStar.trans hreach hcfg', hhalt⟩

/-- Constructive non-halting corollary on the raw Turing machine `target`. -/
theorem isDoesNotHalt_target_iff_forall_odd_A_rem :
    IsDoesNotHalt target ↔ ∀ j m : ℕ, ¬ ReachesStar target (init []) (A_rem 0 1 (2 * j + 1) m) := by
  rw [IsValidAcceleration.isDoesNotHalt_iff is_valid_acceleration]
  rw [← IsValidAcceleration.isHalt_iff_constructive is_valid_acceleration,
    isHalt_target_iff_reaches_odd_A_rem]
  constructor
  · intro h j m hr
    exact h ⟨j, m, hr⟩
  · rintro h ⟨j, m, hr⟩
    exact h j m hr

end Holdout623
