import Holdout623.SingleLayer
import Holdout623.Cascade

/-!
# Harmless Underflows, Post-Underflow Self-Healing Reset & Infinite Garden-of-Eden Theorem

Zero-underflow (`a ≥ minA b`, `CONJ-008`) is a *sufficient* condition for non-halting, **not** a
necessary one. This module develops the exact theory of **harmless underflows** (`a < minA b` with
`drainB a b d ≠ none`), proves that every harmless underflow in `EvenState` self-heals in a single
step, establishes weaker sufficient invariants for `IsDoesNotHalt target` that allow infinitely many
harmless underflows, and proves via number-theoretic density separation that infinitely many 1-step
halting configurations in `EvenState` are global Garden-of-Eden states:

1. **Unbounded Harmless-Underflow Families (`drainB_zero_pow3_sub_one`, `drainB_harmlessB`)**:
   - At `a = 0`, `drainB 0 (3 ^ m - 1) d` undergoes `m` consecutive harmless underflows and never
     halts (`some (.D 0 d')`).
   - For *every* `a, m : ℕ`, `harmlessB a m` satisfies `a % 2 = harmlessB a m % 2`, strictly
     exceeds the `7 * 3 ^ a` shield (`8 * 3 ^ a + 1 ≤ 2 * harmlessB a m`, arbitrarily far as
     `m → ∞`), experiences genuine underflow (`a < minA (harmlessB a m)`), and never halts.
   - At `a = 0`, `drainB 0 (6 * (q + 1)) d` immediately recovers `a` from `0` to `1`.
2. **Post-Underflow Self-Healing Reset (`drainBEven_post_underflow_safe`, `predecessor_of_halt1_no_underflow`)**:
   Whenever *any* parity-matched call `drainBEven α₀ β₀ δ₀ = some s₁` experiences at least one
   harmless underflow (`α₀ < minA β₀`), the resulting state `s₁` satisfies `evenNext s₁ ≠ none` and
   `s₁` executes its next transition with *zero* underflows. Consequently:
   - Underflows can never occur on two consecutive `evenNext` steps anywhere in `EvenState`.
   - **Every** predecessor in `EvenState` of **every** 1-step halting state has *zero* underflows.
   - Combining with `psi_injective_of_parity`, every 1-step halting state `.D x d` with `d ≠ 14`
     has global in-degree **at most 2** across all of `EvenState`.
3. **Weaker Non-Halting Principle Permitting Harmless Underflows (`isDoesNotHalt_of_invariant_allowing_underflow`)**:
   Any forward-closed invariant on `EvenState` whose transitions are certified safe via *either*
   `minA` *or* harmless-underflow survival implies `IsDoesNotHalt target`, even if infinitely many
   underflows occur along the orbit.
4. **Infinite Global Garden-of-Eden Halting Configurations (`unbounded_garden_of_eden_halting_states`,
   `infinite_garden_of_eden_halting_sequence`)**:
   Constructing 19 disjoint mod-54 1-step halting families (`19 / 27 > 2 / 3`) against the `≤ 18 / 27`
   image density imposed by `psi b ≥ 3 * b` and `predecessor_of_halt1_no_underflow` proves that
   there exist infinitely many (arbitrarily large) global Garden-of-Eden 1-step halting states.
-/

namespace Holdout623

open BusyBeaver
open BusyBeaver.Excursion
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

private theorem pow3_odd' (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem pow3_ge_one' (n : ℕ) : 1 ≤ 3 ^ n :=
  Nat.pos_of_ne_zero (pow_ne_zero n (by decide))

private theorem two_mul_add_one_le_pow3 (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ']; omega

/-! ## 1. Infinite Harmless-Underflow Families & `a = 0` Recovery -/

/-- For every `m, d : ℕ`, `drainB 0 (3 ^ m - 1) d` undergoes `m` consecutive harmless underflows
at `a = 0` and terminates safely at `some (.D 0 d')` without halting. -/
theorem drainB_zero_pow3_sub_one (m : ℕ) : ∀ d : ℕ,
    ∃ d' : ℕ, drainB 0 (3 ^ m - 1) d = some (.D 0 d') := by
  induction m with
  | zero =>
    intro d
    exact ⟨d, by rw [drainB]; simp⟩
  | succ m ih =>
    intro d
    have hp := pow3_ge_one' m
    have heq : 3 ^ (m + 1) - 1 = 3 * (3 ^ m - 1) + 2 := by
      have : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      omega
    rw [heq, drainB_three_mul_add_two]
    simp only [↓reduceIte]
    exact ih (d + 6 * (3 ^ m - 1) + 7)

theorem minA_pow3_sub_one_pos (m : ℕ) : 1 ≤ minA (3 ^ (m + 1) - 1) := by
  have hp := pow3_ge_one' m
  have heq : 3 ^ (m + 1) - 1 = 3 * (3 ^ m - 1) + 2 := by
    have : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    omega
  rw [heq, minA_3j2]
  omega

/-- Explicit two-parameter family of parity-matched inputs `harmlessB a m` that strictly exceed the
`7 * 3 ^ a` shield (arbitrarily far as `m → ∞`), experience genuine underflow (`a < minA b`), and
still never halt. -/
def harmlessB : ℕ → ℕ → ℕ
  | 0, m => 3 ^ (m + 2) - 1
  | a + 1, m => 3 * (harmlessB a m - 1) + 2

/-- **Theorem (`THM-HARMLESS-UNDERFLOW-BEYOND-SHIELD`)**:
For every `a, m, d : ℕ`, `b = harmlessB a m` satisfies:
1. `a % 2 = b % 2` (valid even-sector parity),
2. `8 * 3 ^ a + 1 ≤ 2 * b` and `3 ^ m ≤ 2 * b` (strictly and arbitrarily far beyond `7 * 3 ^ a`),
3. `a < minA b` (guaranteed internal underflow), and
4. `∃ d', drainB a b d = some (.D 0 d')` (harmless survival without halting). -/
theorem drainB_harmlessB (a m : ℕ) :
    a % 2 = harmlessB a m % 2 ∧
    8 * 3 ^ a + 1 ≤ 2 * harmlessB a m ∧
    3 ^ m ≤ 2 * harmlessB a m ∧
    a < minA (harmlessB a m) ∧
    ∀ d : ℕ, ∃ d' : ℕ, drainB a (harmlessB a m) d = some (.D 0 d') := by
  induction a with
  | zero =>
    dsimp [harmlessB]
    have hodd := pow3_odd' (m + 2)
    have hp := pow3_ge_one' m
    have hpow2 : 3 ^ (m + 2) = 9 * 3 ^ m := by
      rw [pow_succ', pow_succ']; ring
    have hmin : 0 < minA (3 ^ (m + 2) - 1) := minA_pow3_sub_one_pos (m + 1)
    refine ⟨by omega, by omega, by omega, hmin, ?_⟩
    intro d
    exact drainB_zero_pow3_sub_one (m + 2) d
  | succ a ih =>
    obtain ⟨hpar, h8, h3m, hmin, hdr⟩ := ih
    dsimp [harmlessB]
    have hp_a := pow3_ge_one' a
    have hb_ge1 : 1 ≤ harmlessB a m := by omega
    have hj1 : harmlessB a m - 1 + 1 = harmlessB a m := by omega
    have h8_next : 8 * 3 ^ (a + 1) + 1 ≤ 2 * (3 * (harmlessB a m - 1) + 2) := by
      rw [pow_succ']; omega
    have hmin_next : a + 1 < minA (3 * (harmlessB a m - 1) + 2) := by
      rw [minA_3j2, hj1]; omega
    refine ⟨by omega, h8_next, by omega, hmin_next, ?_⟩
    intro d
    rw [drainB_three_mul_add_two]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hj1]
    exact hdr (d + 6 * (harmlessB a m - 1) + 5)

/-- Explicit `a = 0` recovery step: whenever `b = 6 * (q + 1)`, `drainB 0 b d` immediately steps
through the `+3` digit branch (`b = 3 * (2 * q + 1) + 3`) and restores `a` from `0` to `1`. -/
theorem drainB_zero_six_mul_recovery (q d : ℕ) :
    drainB 0 (6 * (q + 1)) d = drainB 1 (2 * q + 1) (d + 12 * q + 15) := by
  have heq : 6 * (q + 1) = 3 * (2 * q + 1) + 3 := by omega
  have hd : d + 6 * (2 * q + 1) + 9 = d + 12 * q + 15 := by omega
  rw [heq, drainB_three_mul_add_three, Nat.zero_add, hd]

/-! ## 2. Post-Underflow Self-Healing Reset & Global In-Degree Bound -/

/-- Across all `(a, b, d)` with `1 ≤ b` and `2 * b ≤ 3 ^ m`, any non-halting run of `drainB`
satisfies `a' + 1 ≤ a + m`. -/
theorem drainB_a_le_of_pow3 (m : ℕ) : ∀ (b a d a' d' : ℕ),
    1 ≤ b → 2 * b ≤ 3 ^ m → drainB a b d = some (.D a' d') → a' + 1 ≤ a + m := by
  induction m with
  | zero =>
    intro b _ _ _ _ hb1 hpow _
    simp at hpow; omega
  | succ m ih =>
    intro b a d a' d' hb1 hpow hdr
    set j := (b - 1) / 3
    rcases hmod : (b - 1) % 3 with _ | _ | _
    · have hb_eq : b = 3 * j + 1 := by omega
      rw [hb_eq, drainB_three_mul_add_one] at hdr
      split_ifs at hdr with ha0
      rcases eq_or_ne j 0 with hj0 | hj0
      · rw [hj0, drainB] at hdr; simp at hdr; obtain ⟨rfl, _⟩ := hdr; omega
      · have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hpow; omega
        have h := ih j (a - 1) (d + 6 * j + 7) a' d' (by omega) hj_pow hdr
        omega
    · have hb_eq : b = 3 * j + 2 := by omega
      rw [hb_eq, drainB_three_mul_add_two] at hdr
      split_ifs at hdr with ha0
      · rcases eq_or_ne j 0 with hj0 | hj0
        · rw [hj0, drainB] at hdr; simp at hdr; obtain ⟨rfl, _⟩ := hdr; omega
        · have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hpow; omega
          have h := ih j 0 (d + 6 * j + 7) a' d' (by omega) hj_pow hdr
          omega
      · have hj1_pow : 2 * (j + 1) ≤ 3 ^ m := by
          rw [pow_succ'] at hpow
          have hodd := pow3_odd' m
          omega
        have h := ih (j + 1) (a - 1) (d + 6 * j + 5) a' d' (by omega) hj1_pow hdr
        omega
    · have hb_eq : b = 3 * j + 3 := by omega
      rw [hb_eq, drainB_three_mul_add_three] at hdr
      rcases eq_or_ne j 0 with hj0 | hj0
      · rw [hj0, drainB] at hdr; simp at hdr; obtain ⟨rfl, _⟩ := hdr
        have hm1 : 1 ≤ m := by
          rcases m with _ | m'
          · simp [hb_eq, hj0] at hpow
          · omega
        omega
      · have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hpow; omega
        have h := ih j (a + 1) (d + 6 * j + 9) a' d' (by omega) hj_pow hdr
        omega

/-- **Lemma (`LEM-UNDERFLOW-OUTPUT-A-BOUND`)**:
Whenever `drainB a b d = some (.D a' d')` undergoes at least one harmless underflow (`a < minA b`)
with `2 * b ≤ 3 ^ m`, the output counter `a'` is crushed down to `a' + 2 ≤ m` (with `2 ≤ m`). -/
theorem drainB_underflow_a_le (m : ℕ) : ∀ (b a d a' d' : ℕ),
    a < minA b → 2 * b ≤ 3 ^ m → drainB a b d = some (.D a' d') → 2 ≤ m ∧ a' + 2 ≤ m := by
  induction m with
  | zero =>
    intro b a _ _ _ hmin hpow _
    have hb0 : b = 0 := by simp at hpow; omega
    subst hb0; simp at hmin
  | succ m ih =>
    intro b a d a' d' hmin hpow hdr
    rcases eq_or_ne b 0 with rfl | hb_pos
    · simp at hmin
    · set j := (b - 1) / 3
      rcases hmod : (b - 1) % 3 with _ | _ | _
      · have hb_eq : b = 3 * j + 1 := by omega
        rw [hb_eq, minA_3j1] at hmin
        rw [hb_eq, drainB_three_mul_add_one] at hdr
        split_ifs at hdr with ha0
        have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hpow; omega
        obtain ⟨hm2, ha'⟩ := ih j (a - 1) (d + 6 * j + 7) a' d' (by omega) hj_pow hdr
        exact ⟨by omega, by omega⟩
      · have hb_eq : b = 3 * j + 2 := by omega
        rw [hb_eq, minA_3j2] at hmin
        rw [hb_eq, drainB_three_mul_add_two] at hdr
        split_ifs at hdr with ha0
        · have hm1 : 1 ≤ m := by
            rcases m with _ | m'
            · simp only [Nat.zero_add, pow_one] at hpow; omega
            · omega
          rcases eq_or_ne j 0 with hj0 | hj0
          · rw [hj0, drainB] at hdr; simp at hdr; obtain ⟨rfl, _⟩ := hdr
            exact ⟨by omega, by omega⟩
          · have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hpow; omega
            have ha' := drainB_a_le_of_pow3 m j 0 (d + 6 * j + 7) a' d' (by omega) hj_pow hdr
            exact ⟨by omega, by omega⟩
        · have hj1_pow : 2 * (j + 1) ≤ 3 ^ m := by
            rw [pow_succ'] at hpow
            have hodd := pow3_odd' m
            omega
          obtain ⟨hm2, ha'⟩ := ih (j + 1) (a - 1) (d + 6 * j + 5) a' d' (by omega) hj1_pow hdr
          exact ⟨by omega, by omega⟩
      · have hb_eq : b = 3 * j + 3 := by omega
        rw [hb_eq, minA_3j3] at hmin
        rw [hb_eq, drainB_three_mul_add_three] at hdr
        have hj_pow : 2 * j ≤ 3 ^ m := by rw [pow_succ'] at hpow; omega
        obtain ⟨hm2, ha'⟩ := ih j (a + 1) (d + 6 * j + 9) a' d' (by omega) hj_pow hdr
        exact ⟨by omega, by omega⟩

private theorem exists_pow3_sandwich : ∀ {b : ℕ}, 1 ≤ b →
    ∃ m : ℕ, 3 ^ m < 2 * b ∧ 2 * b ≤ 3 ^ (m + 1)
  | 0, hb => by omega
  | 1, _ => ⟨0, by decide, by decide⟩
  | b + 2, _ => by
    obtain ⟨m, hgt, hle⟩ := exists_pow3_sandwich (b := b + 1) (by omega)
    by_cases hnext : 2 * (b + 2) ≤ 3 ^ (m + 1)
    · exact ⟨m, by omega, hnext⟩
    · refine ⟨m + 1, by omega, ?_⟩
      rw [pow_succ']
      have hp := pow3_ge_one' (m + 1)
      omega

/-- Predicate stating that `s : EvenState` executes its `evenNext` step with *zero* internal
underflows (either via the `x = 0 ∧ d % 2 = 1` shortcut or with `minA β ≤ α`). -/
def NoUnderflowAt : EvenState → Prop
  | .D x d =>
    if x = 0 ∧ d % 2 = 1 then True
    else if d % 2 = 1 ∧ 2 * x ≥ d + 5 then minA (d + 3) ≤ 2 * x - d - 5
    else if d % 2 = 1 then minA (2 * x - 1) ≤ d + 4 - 2 * x
    else if 2 * x ≥ d + 2 then minA (d + 2) ≤ 2 * x - d - 2
    else minA (2 * x + 1) ≤ d + 1 - 2 * x

theorem evenNext_ne_none_of_noUnderflowAt {s : EvenState} (h : NoUnderflowAt s) :
    evenNext s ≠ none := by
  rcases s with ⟨x, d⟩
  dsimp [NoUnderflowAt] at h
  dsimp [evenNext, drainBEven]
  split_ifs at h ⊢ with h1 h2 h3 h4
  · simp
  · rw [(drainB_eq_of_ge_minA (d + 3) (2 * x - d - 5) 5 h).1]; simp
  · rw [(drainB_eq_of_ge_minA (2 * x - 1) (d + 4 - 2 * x) 3 h).1]; simp
  · rw [(drainB_eq_of_ge_minA (d + 2) (2 * x - d - 2) 2 h).1]; simp
  · rw [(drainB_eq_of_ge_minA (2 * x + 1) (d + 1 - 2 * x) 0 h).1]; simp

/-- **Theorem (`THM-POST-UNDERFLOW-SELF-HEALING`)**:
Whenever any parity-matched call `drainBEven α₀ β₀ δ₀ = some s₁` experiences at least one harmless
underflow (`α₀ < minA β₀`), the output state `s₁ = .D x₁ d₁` is crushed into the deep turnaround
zone (`6 * x₁ + 6 ≤ d₁`), satisfies `NoUnderflowAt s₁` (zero underflows on its next step), and
cannot halt on its next step (`evenNext s₁ ≠ none`). -/
theorem drainBEven_post_underflow_safe {α₀ β₀ δ₀ x₁ d₁ : ℕ}
    (hpar : α₀ % 2 = β₀ % 2)
    (hunder : α₀ < minA β₀)
    (hdr : drainBEven α₀ β₀ δ₀ = some (.D x₁ d₁)) :
    6 * x₁ + 6 ≤ d₁ ∧ NoUnderflowAt (.D x₁ d₁) ∧ evenNext (.D x₁ d₁) ≠ none := by
  have hβ1 : 1 ≤ β₀ := by
    rcases eq_or_ne β₀ 0 with rfl | hne
    · simp at hunder
    · omega
  unfold drainBEven at hdr
  rcases hdrB : drainB α₀ β₀ δ₀ with _ | ⟨a₁, d₁'⟩
  · rw [hdrB] at hdr; cases hdr
  · rw [hdrB] at hdr
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hdr
    rcases hdr with ⟨hx₁_eq, rfl⟩
    have ha₁_even : a₁ % 2 = 0 := drainB_even β₀ α₀ δ₀ a₁ d₁' hpar hdrB
    have ha₁_2x : a₁ = 2 * x₁ := by omega
    rw [ha₁_2x] at hdrB
    obtain ⟨m, hm_gt, hm_le⟩ := exists_pow3_sandwich hβ1
    obtain ⟨_, hx_le⟩ := drainB_underflow_a_le (m + 1) β₀ α₀ δ₀ (2 * x₁) d₁' hunder hm_le hdrB
    have hd_ge := drainB_d_ge_three_mul β₀ α₀ δ₀ (2 * x₁) d₁' hdrB
    have hlin := two_mul_add_one_le_pow3 m
    have hd_m : 3 * m + 3 ≤ d₁' := by omega
    have hd_6x : 6 * x₁ + 6 ≤ d₁' := by omega
    have hnoU : NoUnderflowAt (.D x₁ d₁') := by
      dsimp [NoUnderflowAt]
      split_ifs with h1 h2 h3 h4
      · omega
      · have hα_ge : m ≤ d₁' + 4 - 2 * x₁ + 1 := by omega
        have hpow_le : 2 * (2 * x₁ - 1) ≤ 3 ^ (d₁' + 4 - 2 * x₁ + 1) := by
          calc 2 * (2 * x₁ - 1)
              ≤ 2 * m + 1 := by omega
            _ ≤ 3 ^ m := hlin
            _ ≤ 3 ^ (d₁' + 4 - 2 * x₁ + 1) := Nat.pow_le_pow_right (by decide) hα_ge
        exact minA_le_of_parity_pow3 (2 * x₁ - 1) (d₁' + 4 - 2 * x₁) (by omega) hpow_le
      · omega
      · have hα_ge : m ≤ d₁' + 1 - 2 * x₁ + 1 := by omega
        have hpow_le : 2 * (2 * x₁ + 1) ≤ 3 ^ (d₁' + 1 - 2 * x₁ + 1) := by
          calc 2 * (2 * x₁ + 1)
              ≤ 2 * m + 1 := by omega
            _ ≤ 3 ^ m := hlin
            _ ≤ 3 ^ (d₁' + 1 - 2 * x₁ + 1) := Nat.pow_le_pow_right (by decide) hα_ge
        exact minA_le_of_parity_pow3 (2 * x₁ + 1) (d₁' + 1 - 2 * x₁) (by omega) hpow_le
    exact ⟨hd_6x, hnoU, evenNext_ne_none_of_noUnderflowAt hnoU⟩

/-- **Corollary (`COR-NO-CONSECUTIVE-UNDERFLOWS`)**:
If `evenNext s₀ = some s₁` and `s₀` experiences an internal underflow (`¬ NoUnderflowAt s₀`), then
`s₁` has *zero* internal underflows (`NoUnderflowAt s₁`) and cannot halt (`evenNext s₁ ≠ none`). -/
theorem evenNext_no_consecutive_underflows {s₀ s₁ : EvenState}
    (hstep : evenNext s₀ = some s₁) (hunder : ¬ NoUnderflowAt s₀) :
    NoUnderflowAt s₁ ∧ evenNext s₁ ≠ none := by
  rcases s₀ with ⟨x₀, d₀⟩
  rcases s₁ with ⟨x₁, d₁⟩
  dsimp [NoUnderflowAt] at hunder
  dsimp [evenNext] at hstep
  split_ifs at hunder hstep with h1 h2 h3 h4
  · exact absurd trivial hunder
  · obtain ⟨_, hno, hne⟩ := drainBEven_post_underflow_safe (by omega) (by omega) hstep
    exact ⟨hno, hne⟩
  · obtain ⟨_, hno, hne⟩ := drainBEven_post_underflow_safe (by omega) (by omega) hstep
    exact ⟨hno, hne⟩
  · obtain ⟨_, hno, hne⟩ := drainBEven_post_underflow_safe (by omega) (by omega) hstep
    exact ⟨hno, hne⟩
  · obtain ⟨_, hno, hne⟩ := drainBEven_post_underflow_safe (by omega) (by omega) hstep
    exact ⟨hno, hne⟩

/-- **Corollary (`THM-HALT1-PREDECESSOR-NO-UNDERFLOW`)**:
Every predecessor `s₀ : EvenState` of *every* 1-step halting configuration `h` (`evenNext h = none`)
executes with **zero** internal underflows (`NoUnderflowAt s₀`). -/
theorem predecessor_of_halt1_no_underflow {s₀ h : EvenState}
    (hstep : evenNext s₀ = some h) (hhalt : evenNext h = none) :
    NoUnderflowAt s₀ := by
  by_contra hunder
  exact (evenNext_no_consecutive_underflows hstep hunder).2 hhalt

private theorem eq_of_drainBEven_noUnderflow {α₁ α₂ β₁ β₂ δ xh dh : ℕ}
    (hp₁ : α₁ % 2 = β₁ % 2) (hp₂ : α₂ % 2 = β₂ % 2)
    (hm₁ : minA β₁ ≤ α₁) (hm₂ : minA β₂ ≤ α₂)
    (hpar_β : β₁ % 2 = β₂ % 2)
    (hs₁ : drainBEven α₁ β₁ δ = some (.D xh dh))
    (hs₂ : drainBEven α₂ β₂ δ = some (.D xh dh)) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  unfold drainBEven at hs₁ hs₂
  obtain ⟨hdr₁, hnn₁, _⟩ := drainB_eq_of_ge_minA β₁ α₁ δ hm₁
  obtain ⟨hdr₂, hnn₂, _⟩ := drainB_eq_of_ge_minA β₂ α₂ δ hm₂
  rw [hdr₁] at hs₁; rw [hdr₂] at hs₂
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁ hs₂
  have hβ_eq : β₁ = β₂ := psi_injective_of_parity hpar_β (by omega)
  subst hβ_eq
  have hd_par := deltaA_parity β₁
  have hα₁_even : ((α₁ : ℤ) + deltaA β₁) % 2 = 0 := by omega
  have hα₂_even : ((α₂ : ℤ) + deltaA β₁) % 2 = 0 := by omega
  exact ⟨by omega, rfl⟩

/-- **Theorem (`THM-HALT1-GLOBAL-INDEGREE-LE-TWO`)**:
Every 1-step halting state `h = .D xh dh` with `dh ≠ 14` has **at most one** Cascade predecessor
and **at most one** Turnaround predecessor across the entire infinite `EvenState` lattice (hence
global in-degree `≤ 2`). -/
theorem halt1_unique_predecessor_per_cone {xh dh x₁ d₁ x₂ d₂ : ℕ}
    (hhalt : evenNext (.D xh dh) = none)
    (hd14 : dh ≠ 14)
    (hs₁ : evenNext (.D x₁ d₁) = some (.D xh dh))
    (hs₂ : evenNext (.D x₂ d₂) = some (.D xh dh))
    (hcone : ((d₁ % 2 = 1 ∧ 2 * x₁ ≥ d₁ + 5) ∨ (d₁ % 2 = 0 ∧ 2 * x₁ ≥ d₁ + 2)) ↔
             ((d₂ % 2 = 1 ∧ 2 * x₂ ≥ d₂ + 5) ∨ (d₂ % 2 = 0 ∧ 2 * x₂ ≥ d₂ + 2))) :
    x₁ = x₂ ∧ d₁ = d₂ := by
  have hno₁ := predecessor_of_halt1_no_underflow hs₁ hhalt
  have hno₂ := predecessor_of_halt1_no_underflow hs₂ hhalt
  have hpar₁ : dh % 2 = (if (d₁ % 2 = 1 ∧ 2 * x₁ ≥ d₁ + 5) ∨ (d₁ % 2 = 0 ∧ 2 * x₁ ≥ d₁ + 2)
      then d₁ % 2 else 1 - d₁ % 2) := by
    dsimp [NoUnderflowAt] at hno₁
    dsimp [evenNext] at hs₁
    split_ifs at hno₁ hs₁ with ha₁ ha₂ ha₃ ha₄
    · simp only [Option.some.injEq, EvenState.D.injEq] at hs₁; exact absurd hs₁.2.symm hd14
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (d₁ + 3); split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (2 * x₁ - 1); split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (d₁ + 2); split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (2 * x₁ + 1); split_ifs <;> omega
  have hpar₂ : dh % 2 = (if (d₂ % 2 = 1 ∧ 2 * x₂ ≥ d₂ + 5) ∨ (d₂ % 2 = 0 ∧ 2 * x₂ ≥ d₂ + 2)
      then d₂ % 2 else 1 - d₂ % 2) := by
    dsimp [NoUnderflowAt] at hno₂
    dsimp [evenNext] at hs₂
    split_ifs at hno₂ hs₂ with hb₁ hb₂ hb₃ hb₄
    · simp only [Option.some.injEq, EvenState.D.injEq] at hs₂; exact absurd hs₂.2.symm hd14
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (d₂ + 3); split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (2 * x₂ - 1); split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (d₂ + 2); split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (2 * x₂ + 1); split_ifs <;> omega
  dsimp [NoUnderflowAt] at hno₁ hno₂
  dsimp [evenNext] at hs₁ hs₂
  split_ifs at hno₁ hs₁ with ha₁ ha₂ ha₃ ha₄ <;>
    split_ifs at hno₂ hs₂ with hb₁ hb₂ hb₃ hb₄
  all_goals
    try (simp only [Option.some.injEq, EvenState.D.injEq] at hs₁; exact absurd hs₁.2.symm hd14)
    try (simp only [Option.some.injEq, EvenState.D.injEq] at hs₂; exact absurd hs₂.2.symm hd14)
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow (by omega) (by omega) hno₁ hno₂ (by omega) hs₁ hs₂
    omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow (by omega) (by omega) hno₁ hno₂ (by omega) hs₁ hs₂
    omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow (by omega) (by omega) hno₁ hno₂ (by omega) hs₁ hs₂
    omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow (by omega) (by omega) hno₁ hno₂ (by omega) hs₁ hs₂
    omega

/-! ## 3. Weaker Sufficient Condition for Non-Halting Permitting Harmless Underflows -/

/-- Sufficient per-step survival certificate on `EvenState`: holds if `s` has zero underflows *or*
survives via harmless underflows (`evenNext s ≠ none`). -/
def SafeStepAllowingUnderflow (s : EvenState) : Prop :=
  NoUnderflowAt s ∨ evenNext s ≠ none

theorem evenNext_ne_none_of_safeStep {s : EvenState} (h : SafeStepAllowingUnderflow s) :
    evenNext s ≠ none := by
  rcases h with hno | hne
  · exact evenNext_ne_none_of_noUnderflowAt hno
  · exact hne

/-- **Theorem (`THM-INVARIANT-ALLOWING-UNDERFLOW`)**:
Zero-underflow is *not* required for non-halting: if an invariant `Inv : EvenState → Prop` holds at
`evenStart`, is preserved under `evenNext`, and implies `SafeStepAllowingUnderflow` (permitting
arbitrarily many harmless underflows along the trajectory), then `IsDoesNotHalt target` holds. -/
theorem isDoesNotHalt_of_invariant_allowing_underflow
    (Inv : EvenState → Prop)
    (hstart : Inv evenStart)
    (hstep : ∀ {s s' : EvenState}, Inv s → evenNext s = some s' → Inv s')
    (hsafe : ∀ s : EvenState, Inv s → SafeStepAllowingUnderflow s) :
    IsDoesNotHalt target := by
  rw [isDoesNotHalt_iff_even_acceleration]
  rintro ⟨n, hn⟩
  suffices h : ∀ k : ℕ, ∃ sk : EvenState,
      (Option.bind · evenNext)^[k] (some evenStart) = some sk ∧ Inv sk by
    obtain ⟨sn, hsn, _⟩ := h n
    rw [hsn] at hn
    cases hn
  intro k
  induction k with
  | zero => exact ⟨evenStart, rfl, hstart⟩
  | succ k ih =>
    obtain ⟨sk, hsk, hinv⟩ := ih
    have hne := evenNext_ne_none_of_safeStep (hsafe sk hinv)
    rcases hnext : evenNext sk with _ | sk'
    · exact absurd hnext hne
    · refine ⟨sk', ?_, hstep hinv hnext⟩
      rw [Function.iterate_succ_apply', hsk, Option.bind_some, hnext]

/-! ## 4. Infinite Global Garden-of-Eden Halting Configurations via Mod-54 Density Separation -/

/-- The 19 pairwise-distinct even residues modulo 54 (`r ∈ {0, ..., 18}`) that yield explicit
1-step halting states in every period `54 * (q + 1) + halt54Res r`. -/
def halt54Res (r : ℕ) : ℕ :=
  if r = 0 then 2 else if r = 1 then 8 else if r = 2 then 10 else if r = 3 then 12
  else if r = 4 then 14 else if r = 5 then 20 else if r = 6 then 26 else if r = 7 then 28
  else if r = 8 then 30 else if r = 9 then 32 else if r = 10 then 34 else if r = 11 then 36
  else if r = 12 then 38 else if r = 13 then 40 else if r = 14 then 42 else if r = 15 then 44
  else if r = 16 then 46 else if r = 17 then 48 else 50

/-- Explicit 1-step halting `EvenState` indexed by `idx : ℕ` (`q = idx / 19`, `r = idx % 19`). -/
def halt54ByIdx (idx : ℕ) : EvenState :=
  let q := idx / 19
  let r := idx % 19
  let d := 54 * (q + 1) + halt54Res r
  if r = 11 then .D (d / 2 + 2) d
  else if r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 8 ∨ r = 13 ∨ r = 14 ∨ r = 16 ∨ r = 17 then .D (d / 2) d
  else .D (d / 2 + 1) d

private theorem halt_mod6_2 (k : ℕ) :
    evenNext (.D ((6 * k + 2) / 2 + 1) (6 * k + 2)) = none := by
  dsimp [evenNext, drainBEven]
  split_ifs <;> try omega
  have hα : 2 * ((6 * k + 2) / 2 + 1) - (6 * k + 2) - 2 = 0 := by omega
  have hβ : (6 * k + 2) + 2 = 3 * (2 * k + 1) + 1 := by omega
  rw [hα, hβ, drainB_three_mul_add_one]
  simp

private theorem halt_mod18_10 (k : ℕ) :
    evenNext (.D ((18 * k + 10) / 2) (18 * k + 10)) = none := by
  dsimp [evenNext, drainBEven]
  split_ifs <;> try omega
  have hα : (18 * k + 10) + 1 - 2 * ((18 * k + 10) / 2) = 1 := by omega
  have hβ : 2 * ((18 * k + 10) / 2) + 1 = 3 * (6 * k + 3) + 2 := by omega
  have hβ' : 6 * k + 3 + 1 = 3 * (2 * k + 1) + 1 := by omega
  rw [hα, hβ, drainB_three_mul_add_two]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hβ', drainB_three_mul_add_one]
  simp

private theorem halt_mod18_12 (k : ℕ) :
    evenNext (.D ((18 * k + 12) / 2) (18 * k + 12)) = none := by
  dsimp [evenNext, drainBEven]
  split_ifs <;> try omega
  have hα : (18 * k + 12) + 1 - 2 * ((18 * k + 12) / 2) = 1 := by omega
  have hβ : 2 * ((18 * k + 12) / 2) + 1 = 3 * (6 * k + 4) + 1 := by omega
  have hβ' : 6 * k + 4 = 3 * (2 * k + 1) + 1 := by omega
  rw [hα, hβ, drainB_three_mul_add_one]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hβ', drainB_three_mul_add_one]
  simp

private theorem halt_mod54_34 (q : ℕ) :
    evenNext (.D ((54 * q + 34) / 2 + 1) (54 * q + 34)) = none := by
  dsimp [evenNext, drainBEven]
  split_ifs <;> try omega
  have hα : 2 * ((54 * q + 34) / 2 + 1) - (54 * q + 34) - 2 = 0 := by omega
  have hβ1 : (54 * q + 34) + 2 = 3 * (18 * q + 11) + 3 := by omega
  have hβ2 : 18 * q + 11 = 3 * (6 * q + 3) + 2 := by omega
  have hβ3 : 6 * q + 3 + 1 = 3 * (2 * q + 1) + 1 := by omega
  rw [hα, hβ1, drainB_three_mul_add_three, Nat.zero_add, hβ2, drainB_three_mul_add_two]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hβ3, drainB_three_mul_add_one]
  simp

private theorem halt_mod54_36 (q : ℕ) :
    evenNext (.D ((54 * q + 36) / 2 + 2) (54 * q + 36)) = none := by
  dsimp [evenNext, drainBEven]
  split_ifs <;> try omega
  have hα : 2 * ((54 * q + 36) / 2 + 2) - (54 * q + 36) - 2 = 2 := by omega
  have hβ1 : (54 * q + 36) + 2 = 3 * (18 * q + 12) + 2 := by omega
  have hβ2 : 18 * q + 12 + 1 = 3 * (6 * q + 4) + 1 := by omega
  have hβ3 : 6 * q + 4 = 3 * (2 * q + 1) + 1 := by omega
  rw [hα, hβ1, drainB_three_mul_add_two]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show 2 - 1 = 1 by rfl, hβ2, drainB_three_mul_add_one]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hβ3, drainB_three_mul_add_one]
  simp

private theorem halt_mod54_40 (q : ℕ) :
    evenNext (.D ((54 * q + 40) / 2) (54 * q + 40)) = none := by
  dsimp [evenNext, drainBEven]
  split_ifs <;> try omega
  have hα : (54 * q + 40) + 1 - 2 * ((54 * q + 40) / 2) = 1 := by omega
  have hβ1 : 2 * ((54 * q + 40) / 2) + 1 = 3 * (18 * q + 13) + 2 := by omega
  have hβ2 : 18 * q + 13 + 1 = 3 * (6 * q + 4) + 2 := by omega
  have hβ3 : 6 * q + 4 = 3 * (2 * q + 1) + 1 := by omega
  rw [hα, hβ1, drainB_three_mul_add_two]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hβ2, drainB_three_mul_add_two, hβ3,
    drainB_three_mul_add_one]
  simp

private theorem halt_mod54_42 (q : ℕ) :
    evenNext (.D ((54 * q + 42) / 2) (54 * q + 42)) = none := by
  dsimp [evenNext, drainBEven]
  split_ifs <;> try omega
  have hα : (54 * q + 42) + 1 - 2 * ((54 * q + 42) / 2) = 1 := by omega
  have hβ1 : 2 * ((54 * q + 42) / 2) + 1 = 3 * (18 * q + 14) + 1 := by omega
  have hβ2 : 18 * q + 14 = 3 * (6 * q + 4) + 2 := by omega
  have hβ3 : 6 * q + 4 = 3 * (2 * q + 1) + 1 := by omega
  rw [hα, hβ1, drainB_three_mul_add_one]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hβ2, drainB_three_mul_add_two, hβ3,
    drainB_three_mul_add_one]
  simp

private def evenD : EvenState → ℕ
  | .D _ d => d

private theorem halt54Res_lt19_check :
    (((List.range 19).all fun r => decide (halt54Res r < 54 ∧ halt54Res r % 2 = 0)) &&
     ((List.range 19).all fun r₁ => (List.range 19).all fun r₂ =>
       decide (halt54Res r₁ = halt54Res r₂ → r₁ = r₂))) = true := by
  decide

private theorem halt54Res_lt_and_even (r : ℕ) : halt54Res r < 54 ∧ halt54Res r % 2 = 0 := by
  by_cases hr : r < 19
  · have hc := (Bool.and_eq_true _ _).mp halt54Res_lt19_check
    exact of_decide_eq_true (List.all_eq_true.mp hc.1 r (List.mem_range.mpr hr))
  · have h50 : halt54Res r = 50 := by
      simp [halt54Res, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
        show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega, show r ≠ 6 by omega,
        show r ≠ 7 by omega, show r ≠ 8 by omega, show r ≠ 9 by omega, show r ≠ 10 by omega,
        show r ≠ 11 by omega, show r ≠ 12 by omega, show r ≠ 13 by omega, show r ≠ 14 by omega,
        show r ≠ 15 by omega, show r ≠ 16 by omega, show r ≠ 17 by omega]
    rw [h50]; decide

private theorem halt54Res_inj {r₁ r₂ : ℕ} (h₁ : r₁ < 19) (h₂ : r₂ < 19)
    (heq : halt54Res r₁ = halt54Res r₂) : r₁ = r₂ := by
  have hc := (Bool.and_eq_true _ _).mp halt54Res_lt19_check
  have row := List.all_eq_true.mp hc.2 r₁ (List.mem_range.mpr h₁)
  exact (of_decide_eq_true (List.all_eq_true.mp row r₂ (List.mem_range.mpr h₂))) heq

private theorem halt54ByIdx_props (idx : ℕ) :
    evenD (halt54ByIdx idx) = 54 * (idx / 19 + 1) + halt54Res (idx % 19) ∧
    evenD (halt54ByIdx idx) % 2 = 0 ∧
    54 * (idx / 19 + 1) ≤ evenD (halt54ByIdx idx) ∧
    evenD (halt54ByIdx idx) < 54 * (idx / 19 + 2) ∧
    evenNext (halt54ByIdx idx) = none := by
  set q := idx / 19
  have hr_lt : idx % 19 < 19 := by omega
  obtain ⟨hlt54, hev54⟩ := halt54Res_lt_and_even (idx % 19)
  have hd_eq : evenD (halt54ByIdx idx) = 54 * (q + 1) + halt54Res (idx % 19) := by
    dsimp [halt54ByIdx, evenD]
    split_ifs <;> rfl
  refine ⟨hd_eq, by omega, by omega, by omega, ?_⟩
  dsimp [halt54ByIdx]
  rcases hmod : idx % 19 with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r'
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1))
    have e : 6 * (9 * (q + 1)) + 2 = 54 * (q + 1) + 2 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 1)
    have e : 6 * (9 * (q + 1) + 1) + 2 = 54 * (q + 1) + 8 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod18_10 (3 * (q + 1))
    have e : 18 * (3 * (q + 1)) + 10 = 54 * (q + 1) + 10 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod18_12 (3 * (q + 1))
    have e : 18 * (3 * (q + 1)) + 12 = 54 * (q + 1) + 12 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 2)
    have e : 6 * (9 * (q + 1) + 2) + 2 = 54 * (q + 1) + 14 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 3)
    have e : 6 * (9 * (q + 1) + 3) + 2 = 54 * (q + 1) + 20 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 4)
    have e : 6 * (9 * (q + 1) + 4) + 2 = 54 * (q + 1) + 26 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod18_10 (3 * (q + 1) + 1)
    have e : 18 * (3 * (q + 1) + 1) + 10 = 54 * (q + 1) + 28 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod18_12 (3 * (q + 1) + 1)
    have e : 18 * (3 * (q + 1) + 1) + 12 = 54 * (q + 1) + 30 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 5)
    have e : 6 * (9 * (q + 1) + 5) + 2 = 54 * (q + 1) + 32 := by omega
    rwa [e] at h
  · dsimp [halt54Res]; exact halt_mod54_34 (q + 1)
  · dsimp [halt54Res]; exact halt_mod54_36 (q + 1)
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 6)
    have e : 6 * (9 * (q + 1) + 6) + 2 = 54 * (q + 1) + 38 := by omega
    rwa [e] at h
  · dsimp [halt54Res]; exact halt_mod54_40 (q + 1)
  · dsimp [halt54Res]; exact halt_mod54_42 (q + 1)
  · dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 7)
    have e : 6 * (9 * (q + 1) + 7) + 2 = 54 * (q + 1) + 44 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod18_10 (3 * (q + 1) + 2)
    have e : 18 * (3 * (q + 1) + 2) + 10 = 54 * (q + 1) + 46 := by omega
    rwa [e] at h
  · dsimp [halt54Res]
    have h := halt_mod18_12 (3 * (q + 1) + 2)
    have e : 18 * (3 * (q + 1) + 2) + 12 = 54 * (q + 1) + 48 := by omega
    rwa [e] at h
  · have hr0 : r' = 0 := by omega
    subst hr0
    dsimp [halt54Res]
    have h := halt_mod6_2 (9 * (q + 1) + 8)
    have e : 6 * (9 * (q + 1) + 8) + 2 = 54 * (q + 1) + 50 := by omega
    rwa [e] at h

private theorem halt54_evenD_inj {i₁ i₂ : ℕ}
    (heq : evenD (halt54ByIdx i₁) = evenD (halt54ByIdx i₂)) : i₁ = i₂ := by
  rw [(halt54ByIdx_props i₁).1, (halt54ByIdx_props i₂).1] at heq
  have h1 := (halt54Res_lt_and_even (i₁ % 19)).1
  have h2 := (halt54Res_lt_and_even (i₂ % 19)).1
  have hq : i₁ / 19 = i₂ / 19 := by omega
  have hr_eq : halt54Res (i₁ % 19) = halt54Res (i₂ % 19) := by omega
  have hr : i₁ % 19 = i₂ % 19 := halt54Res_inj (by omega) (by omega) hr_eq
  omega

/-- Elementary core-Lean list pigeonhole infrastructure (zero external imports). -/
private def removeFirst : List ℕ → ℕ → List ℕ
  | [], _ => []
  | y :: ys, x => if x = y then ys else y :: removeFirst ys x

private theorem removeFirst_length_add_one : ∀ {l : List ℕ} {x : ℕ}, x ∈ l →
    (removeFirst l x).length + 1 = l.length
  | [], _, h => by cases h
  | y :: ys, x, h => by
    dsimp [removeFirst]
    split_ifs with heq
    · rfl
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl heq
      · simp [removeFirst_length_add_one hmem]

private theorem mem_removeFirst_of_ne : ∀ {l : List ℕ} {x y : ℕ},
    y ≠ x → y ∈ l → y ∈ removeFirst l x
  | [], _, _, _, h => by cases h
  | z :: zs, x, y, hne, h => by
    dsimp [removeFirst]
    split_ifs with heq
    · subst heq
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_removeFirst_of_ne hne hmem)

private def AllDistinct : List ℕ → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ AllDistinct xs

private theorem length_le_of_allDistinct_subset : ∀ {l₁ l₂ : List ℕ},
    AllDistinct l₁ → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, ⟨hx_not_mem, hdist⟩, hsub => by
    have hx_in : x ∈ l₂ := hsub x (List.mem_cons_self ..)
    have hlen := removeFirst_length_add_one hx_in
    have hsub' : ∀ y ∈ xs, y ∈ removeFirst l₂ x := by
      intro y hy
      have hy_ne : y ≠ x := fun h => by subst h; exact hx_not_mem hy
      exact mem_removeFirst_of_ne hy_ne (hsub y (List.mem_cons_of_mem _ hy))
    have hih := length_le_of_allDistinct_subset hdist hsub'
    simp only [List.length_cons]
    omega

private def mapIota (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => f n :: mapIota f n

private theorem mapIota_length (f : ℕ → ℕ) : ∀ n : ℕ, (mapIota f n).length = n
  | 0 => rfl
  | n + 1 => by simp [mapIota, mapIota_length f n]

private theorem mem_mapIota_iff (f : ℕ → ℕ) : ∀ {n x : ℕ},
    x ∈ mapIota f n ↔ ∃ i < n, f i = x
  | 0, x => by simp [mapIota]
  | n + 1, x => by
    simp only [mapIota, List.mem_cons, mem_mapIota_iff f]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_ne i n with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem mapIota_allDistinct {f : ℕ → ℕ} (hinj : Function.Injective f) :
    ∀ n : ℕ, AllDistinct (mapIota f n)
  | 0 => trivial
  | n + 1 => by
    refine ⟨?_, mapIota_allDistinct hinj n⟩
    rw [mem_mapIota_iff]
    rintro ⟨i, hi, heq⟩
    have := hinj heq
    omega

/-- Any 1-step halting state `h` with even `d`, `54 ≤ d < 54 * (K + 1)`, and at least one
predecessor in `EvenState` has its `d`-coordinate inside the 2-branch `psi` image of size at most
`18 * (K + 1)`. -/
private theorem reachable_halt1_evenD_mem (K : ℕ) {h s₀ : EvenState}
    (hhalt : evenNext h = none)
    (hd_even : evenD h % 2 = 0)
    (hd54 : 54 ≤ evenD h)
    (hd_lt : evenD h < 54 * (K + 1))
    (hstep : evenNext s₀ = some h) :
    evenD h ∈
      mapIota (fun j => psi (2 * j + 2) + 2) (9 * (K + 1)) ++
      mapIota (fun j => psi (2 * j + 1) + 3) (9 * (K + 1)) := by
  have hno := predecessor_of_halt1_no_underflow hstep hhalt
  rcases h with ⟨xh, dh⟩
  rcases s₀ with ⟨x₀, d₀⟩
  dsimp [evenD] at hd_even hd54 hd_lt ⊢
  dsimp [NoUnderflowAt] at hno
  dsimp [evenNext] at hstep
  split_ifs at hno hstep with h1 h2 h3 h4
  · simp only [Option.some.injEq, EvenState.D.injEq] at hstep
    omega
  · unfold drainBEven at hstep
    rw [(drainB_eq_of_ge_minA _ _ _ hno).1] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hp := psi_parity (d₀ + 3)
    omega
  · unfold drainBEven at hstep
    rw [(drainB_eq_of_ge_minA _ _ _ hno).1] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hd_eq := hstep.2.symm
    have hpsi_ge : 3 * (2 * x₀ - 1) ≤ psi (2 * x₀ - 1) := by unfold psi; omega
    set j := x₀ - 1
    have h2j1 : 2 * x₀ - 1 = 2 * j + 1 := by omega
    rw [h2j1] at hd_eq hpsi_ge
    rw [List.mem_append]
    exact Or.inr ((mem_mapIota_iff _).mpr ⟨j, by omega, hd_eq.symm⟩)
  · unfold drainBEven at hstep
    rw [(drainB_eq_of_ge_minA _ _ _ hno).1] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hd_eq := hstep.2.symm
    have hpsi_ge : 3 * (d₀ + 2) ≤ psi (d₀ + 2) := by unfold psi; omega
    set j := d₀ / 2
    have h2j2 : d₀ + 2 = 2 * j + 2 := by omega
    rw [h2j2] at hd_eq hpsi_ge
    rw [List.mem_append, mem_mapIota_iff]
    exact Or.inl ⟨j, by omega, hd_eq.symm⟩
  · unfold drainBEven at hstep
    rw [(drainB_eq_of_ge_minA _ _ _ hno).1] at hstep
    simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hstep
    have hp := psi_parity (2 * x₀ + 1)
    omega

/-- **Theorem (`THM-UNBOUNDED-GARDEN-OF-EDEN`)**:
For every mass bound `N : ℕ`, there exists a 1-step halting state `h : EvenState` with
`N < evenMass h` that is a global Garden-of-Eden state (`∀ s : EvenState, evenNext s ≠ some h`). -/
theorem unbounded_garden_of_eden_halting_states (N : ℕ) :
    ∃ h : EvenState,
      N < evenMass h ∧ evenNext h = none ∧ ∀ s : EvenState, evenNext s ≠ some h := by
  by_contra hnone_all
  push Not at hnone_all
  let K := 19 * N + 19
  let f := fun idx => evenD (halt54ByIdx idx)
  let l_halt := mapIota f (19 * K)
  let l_bad :=
    mapIota f (19 * N) ++
    (mapIota (fun j => psi (2 * j + 2) + 2) (9 * (K + 1)) ++
     mapIota (fun j => psi (2 * j + 1) + 3) (9 * (K + 1)))
  have hdist : AllDistinct l_halt := mapIota_allDistinct (fun _ _ h => halt54_evenD_inj h) (19 * K)
  have hsub : ∀ d ∈ l_halt, d ∈ l_bad := by
    intro d hd
    obtain ⟨idx, hidx_lt, rfl⟩ := (mem_mapIota_iff f).mp hd
    by_cases hsmall : idx < 19 * N
    · rw [List.mem_append]
      exact Or.inl ((mem_mapIota_iff f).mpr ⟨idx, hsmall, rfl⟩)
    · obtain ⟨_, hd_even, hd_ge, hd_lt_q, hhalt⟩ := halt54ByIdx_props idx
      have hmass_gt : N < evenMass (halt54ByIdx idx) := by
        rcases hst : halt54ByIdx idx with ⟨xh, dh⟩
        rw [hst] at hd_ge
        dsimp [evenD] at hd_ge
        dsimp [evenMass]
        omega
      obtain ⟨s₀, hs₀⟩ := hnone_all (halt54ByIdx idx) hmass_gt hhalt
      have hd54 : 54 ≤ evenD (halt54ByIdx idx) := by omega
      have hd_lt : evenD (halt54ByIdx idx) < 54 * (K + 1) := by omega
      rw [List.mem_append]
      exact Or.inr (reachable_halt1_evenD_mem K hhalt hd_even hd54 hd_lt hs₀)
  have hle := length_le_of_allDistinct_subset hdist hsub
  have hlen1 : l_halt.length = 19 * K := mapIota_length f (19 * K)
  have hlen2 : l_bad.length = 19 * N + (9 * (K + 1) + 9 * (K + 1)) := by
    simp [l_bad, List.length_append, mapIota_length]
  have hK : K = 19 * N + 19 := rfl
  omega

/-- **Corollary (`COR-INFINITE-GARDEN-OF-EDEN-SEQUENCE`)**:
There exists an infinite, strictly mass-increasing (hence injective) sequence `seq : ℕ → EvenState`
of 1-step halting configurations, each of which has **zero** predecessors anywhere in `EvenState`
and is unreachable from `evenStart`. -/
theorem infinite_garden_of_eden_halting_sequence :
    ∃ seq : ℕ → EvenState,
      Function.Injective seq ∧
      ∀ n : ℕ,
        evenMass (seq n) < evenMass (seq (n + 1)) ∧
        evenNext (seq n) = none ∧
        (∀ s : EvenState, evenNext s ≠ some (seq n)) ∧
        ¬ CollatzReachesStar evenNext evenStart (seq n) := by
  classical
  let stepFn : EvenState → EvenState := fun prev =>
    Classical.choose (unbounded_garden_of_eden_halting_states (evenMass prev))
  have hstepFn : ∀ prev : EvenState,
      evenMass prev < evenMass (stepFn prev) ∧
      evenNext (stepFn prev) = none ∧
      ∀ s : EvenState, evenNext s ≠ some (stepFn prev) :=
    fun prev => Classical.choose_spec (unbounded_garden_of_eden_halting_states (evenMass prev))
  let seq : ℕ → EvenState := fun n => stepFn^[n + 1] (.D 0 8)
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = stepFn (seq n) := by
    intro n
    simp only [seq, Function.iterate_succ_apply']
  have hmono : ∀ a b : ℕ, a < b → evenMass (seq a) < evenMass (seq b) := by
    intro a b hlt
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep_b := (hstepFn (seq b)).1
      rw [← hseq_succ b] at hstep_b
      rcases eq_or_ne a b with rfl | hne
      · exact hstep_b
      · exact Nat.lt_trans (ih (by omega)) hstep_b
  refine ⟨seq, ?_, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := hmono i j hlt; rw [hij] at this; omega
    · rfl
    · have := hmono j i hgt; rw [hij] at this; omega
  · intro n
    have hcur : seq n = stepFn (stepFn^[n] (.D 0 8)) := by
      simp only [seq, Function.iterate_succ_apply']
    obtain ⟨hmass0, hhalt, hgoe⟩ := hstepFn (stepFn^[n] (.D 0 8))
    rw [← hcur] at hmass0 hhalt hgoe
    refine ⟨hmono n (n + 1) (by omega), hhalt, hgoe, ?_⟩
    rintro ⟨k, hk⟩
    rcases k with _ | k'
    · simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at hk
      rw [← hk] at hmass0
      have hm0 : 8 ≤ evenMass (stepFn^[n] (.D 0 8)) := by
        clear * - hstepFn
        induction n with
        | zero => decide
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          have := (hstepFn (stepFn^[m] (.D 0 8))).1
          omega
      have hes : evenMass evenStart = 7 := rfl
      rw [hes] at hmass0
      omega
    · unfold CollatzReachesIn at hk
      rw [Function.iterate_succ_apply'] at hk
      cases hprev : (Option.bind · evenNext)^[k'] (some evenStart) with
      | none => rw [hprev, Option.bind_none] at hk; cases hk
      | some sprev =>
        rw [hprev, Option.bind_some] at hk
        exact hgoe sprev hk

end Holdout623
