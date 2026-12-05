import BusyBeaver.Calculi.Excursion
import BusyBeaver.BB6.Accelerations.FixedArityReduction.M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA
import BusyBeaver.BB6.Accelerations.FixedArityReduction.M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE

/-!
# Cross-Cryptid Cascade Theory: Exact Target Reductions for Holdouts #746 and #644

To demonstrate how the parity-shield + deterministic cascade analysis developed for Holdout #623
applies systematically across the BB(6) *Shielded Single-Base Exponential Cascade* family
(Secondary Objective #6), this module establishes complete machine-level halting/non-halting
reductions for two sibling holdouts:

## Part I — Holdout #746 (`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`)
1. **`isCryptid_746`**: Formal `IsCryptid` certificate (`ps.length = 1 ≤ 16`).
2. **Even-`b` Turnaround Parity Shield (`even_b_step_746`)**: Every state `.C a b` with `b ≥ 2`
   even steps without halting to `.C a' b'` with `b'` even, confining halting to the reload portal
   `.C a₀ 0 ↦ .C 2 (2 * a₀ + 1)`.
3. **Exact Base-2 Target Theorem (`isHalt_746_iff_reaches_expTarget`,
   `isDoesNotHalt_746_iff_avoids_expTarget`)**:
   `IsDoesNotHalt target ↔ ∀ n, ¬ CollatzReachesStar highLevelNext (.C 0 2) (.C (4 * 2^n - n - 4) 0)`
   (correcting the informal `- 6` constant in upstream `Hardness.lean` to `- 4`).

## Part II — Holdout #644 (`1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`)
1. **`isCryptid_644`**: Formal `IsCryptid` certificate (`ps.length = 2 ≤ 16`).
2. **Odd-`d` Parity Shield (`odd_d_step_644`)**: Every state `.E b d` with `d` odd and
   `d ≠ 2 * b + 1` steps without halting to `.E b' d'` with `d'` odd; the sole portal into even `d`
   is `.E b (2 * b + 1) ↦ .E 0 (4 * b + 6)`.
3. **Dead-End Secondary Reloads & Mod-4 Obstruction (`reload_safe_644`,
   `isHalt_644_iff_reaches_base4Target`, `isDoesNotHalt_644_iff_avoids_base4Target`)**:
   Proves that secondary `rem = 1` reloads `.E 0 (16 * 2^k - 12)` (`k ≥ 1`) *never* halt or
   re-reload, and that a `mod 4` congruence obstruction eliminates all odd cascade depths `k`,
   strengthening upstream `Hardness.lean`'s $2^{k+3}$ condition to a pure **base-4** target set:
   $$b = 4 \cdot 4^{r+1} - r - 6 \in \{10, 57, 248, 1015, 4086, \dots\}, \qquad d = 2b + 1.$$
-/

namespace Holdout623.RelatedCryptids

open BusyBeaver
open BusyBeaver.Excursion

/-- `4 * 2 ^ n ≥ n + 4` for all `n : ℕ`. -/
theorem four_mul_pow2_ge (n : ℕ) : n + 4 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem pow2_ge_one (k : ℕ) : 1 ≤ 2 ^ k :=
  Nat.pos_of_ne_zero (pow_ne_zero k (by decide))

/-- Cumulative cascade decrement `8 * 2 ^ k - 2 * k - 8` after `k` cascade steps (shared by both
Holdout #746 and Holdout #644!). -/
def casSum746 (k : ℕ) : ℕ :=
  8 * 2 ^ k - 2 * k - 8

section Holdout746

open BusyBeaver.M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA

/-- Holdout #746 (`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`) is a formal `IsCryptid`. -/
theorem isCryptid_746 : IsCryptid target :=
  ⟨ps, by decide, is_closed_pattern_set.1, is_closed_pattern_set.2⟩

/-- Exact $n$-th exponential halting target `4 * 2 ^ n - n - 4` at the reload section `.C a₀ 0`. -/
def expTarget746 (n : ℕ) : ℕ :=
  4 * 2 ^ n - n - 4

/-! ## 1. Even-`b` Turnaround & Cascade Parity Shield -/

/-- From any `.C a b` with `b ≥ 2` and `b % 2 = 0`, `highLevelNext` never halts and preserves
`b' % 2 = 0`. -/
theorem even_b_step_746 {a b : ℕ} (hb2 : b ≥ 2) (heven : b % 2 = 0) :
    ∃ a' b', highLevelNext (.C a b) = some (.C a' b') ∧ b' % 2 = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 2 := ⟨b - 2, by omega⟩
  have hd_even : d % 2 = 0 := by omega
  have hd_not_odd : ¬ (d % 2 = 1) := by omega
  dsimp [highLevelNext]
  by_cases hcas : d ≥ 2 * a
  · refine ⟨2 * a + 2, d - 2 * a, ?_, by omega⟩
    simp [hcas]
  · refine ⟨(6 * a + d + 8) / 4, (6 * a + d + 8) % 4, ?_, by omega⟩
    simp [hcas, hd_not_odd]

/-! ## 2. Deterministic Odd-`b` Cascade from `.C a₀ 0` -/

/-- Cascade `a`-value `2 ^ (k + 2) - 2` at cascade depth `k`. -/
def casA746 (k : ℕ) : ℕ :=
  2 ^ (k + 2) - 2

private theorem casA746_ge_two (k : ℕ) : 2 ≤ casA746 k := by
  unfold casA746
  have h := pow2_ge_one k
  have h4 : 4 ≤ 2 ^ (k + 2) := by rw [pow_succ, pow_succ]; omega
  omega

private theorem casA746_succ (k : ℕ) : 2 * casA746 k + 2 = casA746 (k + 1) := by
  unfold casA746
  have h := pow2_ge_one k
  have h4 : 4 ≤ 2 ^ (k + 2) := by rw [pow_succ, pow_succ]; omega
  rw [pow_succ' 2 (k + 2)]
  omega

private theorem casSum746_succ (k : ℕ) : casSum746 k + casA746 (k + 1) = casSum746 (k + 1) := by
  unfold casSum746 casA746
  have h := pow2_ge_one k
  have h8 : 8 * 2 ^ k ≥ 2 * k + 8 := by
    have hge := four_mul_pow2_ge k
    omega
  have hp : 2 ^ (k + 1 + 2) = 8 * 2 ^ k := by
    rw [pow_succ, pow_succ, pow_succ]; ring
  rw [hp, pow_succ 2 k]
  omega

private theorem iterate_bind_hl746_none (m : ℕ) :
    (Option.bind · highLevelNext)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Option.bind_none, ih]

private theorem reachesIn_trans_746 {m n : ℕ} {s₁ s₂ s₃ : HighLevelState}
    (h1 : CollatzReachesIn highLevelNext m s₁ s₂)
    (h2 : CollatzReachesIn highLevelNext n s₂ s₃) :
    CollatzReachesIn highLevelNext (m + n) s₁ s₃ := by
  unfold CollatzReachesIn at h1 h2 ⊢
  rw [Nat.add_comm m n, Function.iterate_add_apply, h1]
  exact h2

private theorem reachesIn_single_746 {s₁ s₂ : HighLevelState}
    (h : highLevelNext s₁ = some s₂) :
    CollatzReachesIn highLevelNext 1 s₁ s₂ := by
  simpa [CollatzReachesIn] using h

/-- Forward halting witness: `.C (expTarget746 n) 0` reaches the halting state `.C (casA746 n) 1`
in `n + 1` high-level steps. -/
theorem expTarget746_halts (n : ℕ) :
    CollatzReachesIn highLevelNext (n + 1) (.C (expTarget746 n) 0) (.C (casA746 n) 1) ∧
    highLevelNext (.C (casA746 n) 1) = none := by
  suffices haux : ∀ k b, b % 2 = 1 →
      CollatzReachesIn highLevelNext k (.C (casA746 0) (b + casSum746 k)) (.C (casA746 k) b) by
    have hstep0 : CollatzReachesIn highLevelNext 1 (.C (expTarget746 n) 0) (.C (casA746 0) (1 + casSum746 n)) := by
      apply reachesIn_single_746
      have hge := four_mul_pow2_ge n
      have hval : 2 * expTarget746 n + 1 = 1 + casSum746 n := by
        unfold expTarget746 casSum746
        omega
      dsimp [highLevelNext, casA746]
      rw [hval]
    have hcas := haux n 1 (by decide)
    have htot := reachesIn_trans_746 hstep0 hcas
    rw [Nat.add_comm 1 n] at htot
    exact ⟨htot, rfl⟩
  intro k
  induction k with
  | zero =>
    intro b _
    have hz : b + casSum746 0 = b := by simp [casSum746]
    rw [hz]
    rfl
  | succ k ih =>
    intro b hb_odd
    have hsum_eq : b + casSum746 (k + 1) = (b + casA746 (k + 1)) + casSum746 k := by
      rw [← casSum746_succ k]
      omega
    have hb'_odd : (b + casA746 (k + 1)) % 2 = 1 := by
      rw [← casA746_succ k]
      omega
    have hprefix := ih (b + casA746 (k + 1)) hb'_odd
    rw [hsum_eq]
    have hlast : CollatzReachesIn highLevelNext 1
        (.C (casA746 k) (b + casA746 (k + 1))) (.C (casA746 (k + 1)) b) := by
      apply reachesIn_single_746
      have ha_eq := casA746_succ k
      have hb_ge2 : b + casA746 (k + 1) ≥ 2 := by
        have := casA746_ge_two (k + 1); omega
      obtain ⟨d, hd⟩ : ∃ d, b + casA746 (k + 1) = d + 2 := ⟨b + casA746 (k + 1) - 2, by omega⟩
      rw [hd]
      have hcas : d ≥ 2 * casA746 k := by omega
      dsimp [highLevelNext]
      simp only [hcas, ↓reduceIte, Option.some.injEq, HighLevelState.C.injEq]
      exact ⟨ha_eq, by omega⟩
    exact reachesIn_trans_746 hprefix hlast

/-- Dichotomy along the deterministic odd-`b` cascade: starting from `.C (casA746 k) b` with `b` odd
and invariant `b + casSum746 k = 2 * a₀ + 1`:
- if `a₀ ≠ expTarget746 n` for all `n`, then every future state stays well-defined until the
  cascade exits into the even-`b` sector (`b' % 2 = 0`)! -/
theorem odd_cascade_exits_even_of_ne_target (b : ℕ) : ∀ (k a₀ : ℕ),
    b % 2 = 1 →
    b + casSum746 k = 2 * a₀ + 1 →
    (∀ n, a₀ ≠ expTarget746 n) →
    ∃ m a' b', m ≥ 1 ∧ b' % 2 = 0 ∧
      CollatzReachesIn highLevelNext m (.C (casA746 k) b) (.C a' b') := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro k a₀ hb_odd hinv hne
    rcases eq_or_ne b 1 with rfl | hb_ne1
    · exfalso
      apply hne k
      have hge := four_mul_pow2_ge k
      unfold expTarget746 casSum746 at *
      omega
    · obtain ⟨d, rfl⟩ : ∃ d, b = d + 2 := ⟨b - 2, by omega⟩
      have hd_odd : d % 2 = 1 := by omega
      by_cases hcas : d ≥ 2 * casA746 k
      · have hstep : highLevelNext (.C (casA746 k) (d + 2)) =
            some (.C (casA746 (k + 1)) (d - 2 * casA746 k)) := by
          dsimp [highLevelNext]
          simp only [hcas, ↓reduceIte, Option.some.injEq, HighLevelState.C.injEq, and_true]
          exact casA746_succ k
        have hlt_b : d - 2 * casA746 k < d + 2 := by omega
        have hodd' : (d - 2 * casA746 k) % 2 = 1 := by omega
        have hinv' : (d - 2 * casA746 k) + casSum746 (k + 1) = 2 * a₀ + 1 := by
          have hs := casSum746_succ k
          have ha := casA746_succ k
          omega
        obtain ⟨m, a', b', hm_pos, hb'_even, hrest⟩ :=
          ih (d - 2 * casA746 k) hlt_b (k + 1) a₀ hodd' hinv' hne
        exact ⟨1 + m, a', b', by omega, hb'_even,
          reachesIn_trans_746 (reachesIn_single_746 hstep) hrest⟩
      · refine ⟨1, (6 * casA746 k + d + 5) / 4, (6 * casA746 k + d + 5) % 4, by omega, by omega, ?_⟩
        apply reachesIn_single_746
        dsimp [highLevelNext]
        simp [hcas, hd_odd]

/-- Deterministic forward progress: if `s₁` reaches `s₂` in `m` steps without halting, and `s₁`
halts in `t` steps (`t < m` vs `t ≥ m`), note that no intermediate state along `s₁ →* s₂` halts! -/
private theorem no_halt_within_reachesIn : ∀ {m t : ℕ} {s₁ s₂ sh : HighLevelState},
    CollatzReachesIn highLevelNext m s₁ s₂ →
    t < m →
    CollatzReachesIn highLevelNext t s₁ sh →
    highLevelNext sh ≠ none
  | 0, _, _, _, _, _, ht, _, _ => by omega
  | m + 1, 0, s₁, s₂, sh, hm, _, ht, hnone => by
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht
    unfold CollatzReachesIn at hm
    rw [Function.iterate_succ_apply, Option.bind_some, hnone, iterate_bind_hl746_none] at hm
    cases hm
  | m + 1, t + 1, s₁, s₂, sh, hm, hlt, ht, hnone => by
    unfold CollatzReachesIn at hm ht
    rw [Function.iterate_succ_apply, Option.bind_some] at hm ht
    cases hs : highLevelNext s₁ with
    | none =>
      rw [hs, iterate_bind_hl746_none] at hm
      cases hm
    | some smid =>
      rw [hs] at hm ht
      exact no_halt_within_reachesIn hm (by omega) ht hnone

private theorem split_reachesIn_746 : ∀ {m t : ℕ} {s₁ s₂ sh : HighLevelState},
    CollatzReachesIn highLevelNext m s₁ s₂ →
    m ≤ t →
    CollatzReachesIn highLevelNext t s₁ sh →
    CollatzReachesIn highLevelNext (t - m) s₂ sh := by
  intro m t s₁ s₂ sh hm hle ht
  unfold CollatzReachesIn at hm ht ⊢
  have hsplit : t = (t - m) + m := by omega
  rw [hsplit, Function.iterate_add_apply, hm] at ht
  exact ht

/-- Any halting path from an even-`b` state `.C a b` (`b % 2 = 0`) must pass through `.C a₀ 0` for
some `a₀ = expTarget746 n` reachable from `.C a b`. -/
theorem even_halt_reaches_expTarget (t : ℕ) : ∀ {a b : ℕ} {sh : HighLevelState},
    b % 2 = 0 →
    CollatzReachesIn highLevelNext t (.C a b) sh →
    highLevelNext sh = none →
    ∃ a₀ n, a₀ = expTarget746 n ∧ CollatzReachesStar highLevelNext (.C a b) (.C a₀ 0) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro a b sh hb_even hreach hnone
    rcases eq_or_ne t 0 with rfl | ht_pos
    · simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at hreach
      subst hreach
      rcases b with _ | _ | d
      · simp [highLevelNext] at hnone
      · omega
      · dsimp [highLevelNext] at hnone
        split_ifs at hnone
    · rcases eq_or_ne b 0 with rfl | hb_pos
      · by_cases hex : ∃ n, a = expTarget746 n
        · obtain ⟨n, hn⟩ := hex
          exact ⟨a, n, hn, ⟨0, rfl⟩⟩
        · push Not at hex
          have hstep0 : CollatzReachesIn highLevelNext 1 (.C a 0) (.C (casA746 0) (2 * a + 1)) :=
            reachesIn_single_746 rfl
          obtain ⟨m, a', b', hm_pos, hb'_even, hcas⟩ :=
            odd_cascade_exits_even_of_ne_target (2 * a + 1) 0 a (by omega)
              (by simp [casSum746]) hex
          have hcycle : CollatzReachesIn highLevelNext (1 + m) (.C a 0) (.C a' b') :=
            reachesIn_trans_746 hstep0 hcas
          by_cases hlt : t < 1 + m
          · exact False.elim (no_halt_within_reachesIn hcycle hlt hreach hnone)
          · have hrem := split_reachesIn_746 hcycle (by omega) hreach
            obtain ⟨a₀, n, hn, ⟨k, hk⟩⟩ := ih (t - (1 + m)) (by omega) hb'_even hrem hnone
            exact ⟨a₀, n, hn, ⟨(1 + m) + k, reachesIn_trans_746 hcycle hk⟩⟩
      · obtain ⟨a', b', hstep, hb'_even⟩ := even_b_step_746 (by omega) hb_even
        have h1 := reachesIn_single_746 hstep
        have hrem := split_reachesIn_746 h1 (by omega) hreach
        obtain ⟨a₀, n, hn, ⟨k, hk⟩⟩ := ih (t - 1) (by omega) hb'_even hrem hnone
        exact ⟨a₀, n, hn, ⟨1 + k, reachesIn_trans_746 h1 hk⟩⟩

/-! ## 3. Machine-Level Halting & Non-Halting Equivalence for Holdout #746 -/

private theorem iterate_eq_none_extract_746 : ∀ {n : ℕ} {s₀ : HighLevelState},
    ((Option.bind · highLevelNext)^[n] (some s₀)).isNone →
    ∃ sh, CollatzReachesStar highLevelNext s₀ sh ∧ highLevelNext sh = none
  | 0, _, h => by simp at h
  | n + 1, s₀, h => by
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hs : highLevelNext s₀ with _ | s₁
    · exact ⟨s₀, ⟨0, rfl⟩, hs⟩
    · rw [hs] at h
      obtain ⟨sh, ⟨k, hk⟩, hnone⟩ := iterate_eq_none_extract_746 h
      exact ⟨sh, ⟨1 + k, reachesIn_trans_746 (reachesIn_single_746 hs) hk⟩, hnone⟩

private theorem collatzHalts_iff_reaches_none_746 :
    CollatzHalts highLevelNext highLevelStart ↔
      ∃ sh, CollatzReachesStar highLevelNext highLevelStart sh ∧ highLevelNext sh = none := by
  constructor
  · rintro ⟨n, hn⟩
    exact iterate_eq_none_extract_746 hn
  · rintro ⟨sh, ⟨m, hm⟩, hnone⟩
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply', hm, Option.bind_some, hnone]
    rfl

/-- **Theorem (`THM-746-EXPTARGET-HALT`)**:
Holdout #746 halts from the blank tape if and only if its high-level acceleration reaches a reload
state `.C (4 * 2 ^ n - n - 4) 0` for some `n : ℕ`. -/
theorem isHalt_746_iff_reaches_expTarget :
    IsHalt target ↔
      ∃ n : ℕ, CollatzReachesStar highLevelNext highLevelStart (.C (expTarget746 n) 0) := by
  rw [IsValidAcceleration.isHalt_iff_constructive is_valid_highLevel_acceleration,
    collatzHalts_iff_reaches_none_746]
  constructor
  · rintro ⟨sh, ⟨t, ht⟩, hnone⟩
    obtain ⟨a₀, n, rfl, hreach⟩ :=
      even_halt_reaches_expTarget t (a := 0) (b := 2) (by decide) ht hnone
    exact ⟨n, hreach⟩
  · rintro ⟨n, ⟨k, hk⟩⟩
    obtain ⟨hcas, hnone⟩ := expTarget746_halts n
    exact ⟨.C (casA746 n) 1, ⟨k + (n + 1), reachesIn_trans_746 hk hcas⟩, hnone⟩

/-- **Theorem (`THM-746-EXPTARGET-NONHALT`)**:
Holdout #746 never halts from the blank tape if and only if every reachable reload state `.C a₀ 0`
avoids the sparse exponential sequence `4 * 2 ^ n - n - 4`. -/
theorem isDoesNotHalt_746_iff_avoids_expTarget :
    IsDoesNotHalt target ↔
      ∀ n : ℕ, ¬ CollatzReachesStar highLevelNext highLevelStart (.C (expTarget746 n) 0) := by
  rw [IsValidAcceleration.isDoesNotHalt_iff is_valid_highLevel_acceleration,
    ← IsValidAcceleration.isHalt_iff_constructive is_valid_highLevel_acceleration,
    isHalt_746_iff_reaches_expTarget]
  push Not
  rfl

end Holdout746

/-! # Part II — Holdout #644 (`1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`) -/

section Holdout644

open BusyBeaver.M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE

/-- Holdout #644 (`1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`) is a formal `IsCryptid`. -/
theorem isCryptid_644 : IsCryptid target :=
  ⟨ps, by decide, is_closed_pattern_set.1, is_closed_pattern_set.2⟩

/-- Pure **base-4** exponential halting target `4 * 4 ^ (r + 1) - r - 6` at the portal `.E b (2*b+1)`
(`r = 0 ↦ 10`, `r = 1 ↦ 57`, `r = 2 ↦ 248`, `r = 3 ↦ 1015`, `r = 4 ↦ 4086`, ...). -/
def base4Target644 (r : ℕ) : ℕ :=
  4 * 4 ^ (r + 1) - r - 6

theorem four_mul_pow4_succ_ge (r : ℕ) : r + 6 ≤ 4 * 4 ^ (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ 4 (r + 1)]
    omega

/-! ## 4. Odd-`d` Parity Shield & Portal Transition -/

/-- Every odd-`d` state `.E b d` with `d ≠ 2 * b + 1` steps without halting to `.E b' d'` with
`d'` odd (`d' % 2 = 1`). -/
theorem odd_d_step_644 {b d : ℕ} (hd_odd : d % 2 = 1) (hne : d ≠ 2 * b + 1) :
    ∃ b' d', highLevelNext (.E b d) = some (.E b' d') ∧ d' % 2 = 1 := by
  dsimp [highLevelNext]
  by_cases hgt : b > d / 2
  · by_cases h1 : b = d / 2 + 1
    · exact ⟨0, 2 * (d + 1) + 3, by simp [h1], by omega⟩
    · by_cases h2 : b = d / 2 + 2
      · exact ⟨2, 2 * (d + 1) + 1, by simp [h2], by omega⟩
      · exact ⟨b - d / 2 - 3, 2 * (d + 1) + 5, by simp [hgt, h1, h2], by omega⟩
  · have hrem_ge4 : d + 1 - 2 * b ≥ 4 := by omega
    have hrem_even : (d + 1 - 2 * b) % 2 = 0 := by omega
    have hn2 : ¬ (d + 1 - 2 * b ≤ 2) := by omega
    have hn3 : ¬ (d + 1 - 2 * b = 3) := by omega
    by_cases h6 : d + 1 - 2 * b ≤ 6
    · exact ⟨2 * b + 2, 2 * (d + 1 - 2 * b) - 7, by simp [hgt, hn2, hn3, h6], by omega⟩
    · exact ⟨2 * b + 4, (d + 1 - 2 * b) - 7, by simp [hgt, hn2, hn3, h6], by omega⟩

/-- On the portal diagonal `d = 2 * b + 1`, `.E b (2 * b + 1)` enters the even-`d` cascade at
`.E 0 (4 * b + 6)`. -/
theorem portal_step_644 (b : ℕ) :
    highLevelNext (.E b (2 * b + 1)) = some (.E 0 (4 * b + 6)) := by
  have hm : (2 * b + 1) / 2 = b := by omega
  have hgt : ¬ (b > (2 * b + 1) / 2) := by omega
  have hle : (2 * b + 1) + 1 - 2 * b ≤ 2 := by omega
  dsimp [highLevelNext]
  simp only [hgt, ↓reduceIte, hle, Option.some.injEq, HighLevelState.E.injEq, true_and]
  omega

/-! ## 5. Even-`d` Cascade, Dead-End Secondary Reloads, and Mod-4 Congruence Obstruction -/

/-- Cascade `b`-value `4 * 2 ^ k - 4` at cascade depth `k`. -/
def casB644 (k : ℕ) : ℕ :=
  4 * 2 ^ k - 4

/-- Cumulative `d`-decrement `8 * 2 ^ k - 2 * k - 8` after `k` cascade steps (note this coincides
identically with `casSum746`!). -/
abbrev casSum644 (k : ℕ) : ℕ :=
  casSum746 k

private theorem casB644_succ (k : ℕ) : 2 * casB644 k + 4 = casB644 (k + 1) := by
  unfold casB644
  have h := pow2_ge_one k
  rw [pow_succ 2 k]
  omega

private theorem casSum644_succ (k : ℕ) :
    casSum644 k + (2 * casB644 k + 6) = casSum644 (k + 1) := by
  unfold casSum644 casSum746 casB644
  have h := pow2_ge_one k
  have h8 : 8 * 2 ^ k ≥ 2 * k + 8 := by
    have hge := four_mul_pow2_ge k
    omega
  rw [pow_succ 2 k]
  omega

private theorem sixteen_pow2_ge (k : ℕ) : 2 * k + 16 ≤ 16 * 2 ^ k := by
  have h := four_mul_pow2_ge k
  omega

private theorem iterate_bind_hl644_none (m : ℕ) :
    (Option.bind · highLevelNext)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Option.bind_none, ih]

private theorem reachesIn_trans_644 {m n : ℕ} {s₁ s₂ s₃ : HighLevelState}
    (h1 : CollatzReachesIn highLevelNext m s₁ s₂)
    (h2 : CollatzReachesIn highLevelNext n s₂ s₃) :
    CollatzReachesIn highLevelNext (m + n) s₁ s₃ := by
  unfold CollatzReachesIn at h1 h2 ⊢
  rw [Nat.add_comm m n, Function.iterate_add_apply, h1]
  exact h2

private theorem reachesIn_single_644 {s₁ s₂ : HighLevelState}
    (h : highLevelNext s₁ = some s₂) :
    CollatzReachesIn highLevelNext 1 s₁ s₂ := by
  simpa [CollatzReachesIn] using h

private theorem cas644_chain (k : ℕ) : ∀ d,
    CollatzReachesIn highLevelNext k (.E 0 (d + casSum644 k)) (.E (casB644 k) d) := by
  induction k with
  | zero =>
    intro d
    have hz : d + casSum644 0 = d := by simp [casSum644, casSum746]
    have hb : casB644 0 = 0 := by simp [casB644]
    rw [hz, hb]
    rfl
  | succ k ih =>
    intro d
    have hsum : d + casSum644 (k + 1) = (d + (2 * casB644 k + 6)) + casSum644 k := by
      rw [← casSum644_succ k]
      omega
    rw [hsum]
    have hpref := ih (d + (2 * casB644 k + 6))
    have hlast : CollatzReachesIn highLevelNext 1
        (.E (casB644 k) (d + (2 * casB644 k + 6))) (.E (casB644 (k + 1)) d) := by
      apply reachesIn_single_644
      have hgt : ¬ (casB644 k > (d + (2 * casB644 k + 6)) / 2) := by omega
      have hn2 : ¬ (d + (2 * casB644 k + 6) + 1 - 2 * casB644 k ≤ 2) := by omega
      have hn3 : ¬ (d + (2 * casB644 k + 6) + 1 - 2 * casB644 k = 3) := by omega
      have hn6 : ¬ (d + (2 * casB644 k + 6) + 1 - 2 * casB644 k ≤ 6) := by omega
      dsimp [highLevelNext]
      simp only [hgt, ↓reduceIte, hn2, hn3, hn6, Option.some.injEq, HighLevelState.E.injEq]
      exact ⟨casB644_succ k, by omega⟩
    exact reachesIn_trans_644 hpref hlast

/-- **Lemma (`LEM-644-RELOAD-SAFE`)**:
For every `k ≥ 1` and `m : ℕ`, a secondary `rem = 1` reload value `16 * 2 ^ k - 12` never collides
with either a `rem = 3` halting target `16 * 2 ^ m - 2 * m - 14` or another `rem = 1` reload target
`16 * 2 ^ m - 2 * m - 16`. -/
theorem reload_safe_644 {k : ℕ} (hk : k ≥ 1) (m : ℕ) :
    16 * 2 ^ k - 12 ≠ 16 * 2 ^ m - 2 * m - 14 ∧
    16 * 2 ^ k - 12 ≠ 16 * 2 ^ m - 2 * m - 16 := by
  have hk_pow : 2 ^ k ≥ 2 := by
    obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
    have := pow2_ge_one u
    rw [pow_succ]
    omega
  rcases eq_or_ne m 0 with rfl | hm_pos
  · omega
  · by_cases hmk : m ≤ k
    · have hle_pow : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hmk
      have hm16 := sixteen_pow2_ge m
      omega
    · have hkm1 : k ≤ m - 1 := by omega
      have hle_pow : 2 ^ k ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) hkm1
      have hm_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hm4 := four_mul_pow2_ge m
      omega

/-- Any even-`d` cascade starting at `.E (casB644 k) d` whose invariant `d₀ = d + casSum644 k`
avoids both `16 * 2^m - 2*m - 14` (`rem = 3`) and `16 * 2^m - 2*m - 16` (`rem = 1`) exits in `≥ 1`
steps back into the shielded odd-`d` sector (`d' % 2 = 1`). -/
theorem even_cascade_exits_odd_of_safe_644 (d : ℕ) : ∀ (k d₀ : ℕ),
    d % 2 = 0 →
    d + casSum644 k = d₀ →
    (∀ m, d₀ ≠ 16 * 2 ^ m - 2 * m - 14) →
    (∀ m, d₀ ≠ 16 * 2 ^ m - 2 * m - 16) →
    ∃ t b' d', t ≥ 1 ∧ d' % 2 = 1 ∧
      CollatzReachesIn highLevelNext t (.E (casB644 k) d) (.E b' d') := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k d₀ hd_even hinv hno_halt hno_rel
    by_cases hgt : casB644 k > d / 2
    · by_cases h1 : casB644 k = d / 2 + 1
      · refine ⟨1, 0, 2 * (d + 1) + 3, by omega, by omega, reachesIn_single_644 ?_⟩
        dsimp [highLevelNext]; simp [h1]
      · by_cases h2 : casB644 k = d / 2 + 2
        · refine ⟨1, 2, 2 * (d + 1) + 1, by omega, by omega, reachesIn_single_644 ?_⟩
          dsimp [highLevelNext]; simp [h2]
        · refine ⟨1, casB644 k - d / 2 - 3, 2 * (d + 1) + 5, by omega, by omega,
            reachesIn_single_644 ?_⟩
          dsimp [highLevelNext]; simp [hgt, h1, h2]
    · -- Here `d ≥ 2 * casB644 k` and `d` is even, so `d - 2 * casB644 k ∈ {0, 2, 4}` or `≥ 6`
      have hd_ge : d ≥ 2 * casB644 k := by omega
      have hsum_val : 2 * casB644 k + casSum644 k = 16 * 2 ^ k - 2 * k - 16 := by
        unfold casB644 casSum644 casSum746
        have h4 := four_mul_pow2_ge k
        omega
      by_cases hd6 : d ≥ 2 * casB644 k + 6
      · have hstep : highLevelNext (.E (casB644 k) d) =
            some (.E (casB644 (k + 1)) (d - (2 * casB644 k + 6))) := by
          have hn2 : ¬ (d + 1 - 2 * casB644 k ≤ 2) := by omega
          have hn3 : ¬ (d + 1 - 2 * casB644 k = 3) := by omega
          have hn6 : ¬ (d + 1 - 2 * casB644 k ≤ 6) := by omega
          dsimp [highLevelNext]
          simp only [hgt, ↓reduceIte, hn2, hn3, hn6, Option.some.injEq, HighLevelState.E.injEq]
          exact ⟨casB644_succ k, by omega⟩
        have hlt_d : d - (2 * casB644 k + 6) < d := by omega
        have hev' : (d - (2 * casB644 k + 6)) % 2 = 0 := by omega
        have hinv' : (d - (2 * casB644 k + 6)) + casSum644 (k + 1) = d₀ := by
          have hs := casSum644_succ k
          omega
        obtain ⟨t, b', d', ht_pos, hd'_odd, hrest⟩ :=
          ih (d - (2 * casB644 k + 6)) hlt_d (k + 1) d₀ hev' hinv' hno_halt hno_rel
        exact ⟨1 + t, b', d', by omega, hd'_odd,
          reachesIn_trans_644 (reachesIn_single_644 hstep) hrest⟩
      · -- Now `2 * casB644 k ≤ d < 2 * casB644 k + 6` with `d` even: `d - 2*casB644 k ∈ {0, 2, 4}`
        by_cases hd0 : d = 2 * casB644 k
        · exfalso
          apply hno_rel k
          have h16 := sixteen_pow2_ge k
          omega
        · by_cases hd2 : d = 2 * casB644 k + 2
          · exfalso
            apply hno_halt k
            have h16 := sixteen_pow2_ge k
            omega
          · have hd4 : d = 2 * casB644 k + 4 := by omega
            refine ⟨1, 2 * casB644 k + 2, 3, by omega, by decide, reachesIn_single_644 ?_⟩
            subst hd4
            have hn2 : ¬ (2 * casB644 k + 4 + 1 - 2 * casB644 k ≤ 2) := by omega
            have hn3 : ¬ (2 * casB644 k + 4 + 1 - 2 * casB644 k = 3) := by omega
            have h6 : 2 * casB644 k + 4 + 1 - 2 * casB644 k ≤ 6 := by omega
            dsimp [highLevelNext]
            simp only [hgt, ↓reduceIte, hn2, hn3, h6, Option.some.injEq,
              HighLevelState.E.injEq, true_and]
            omega

/-- Mod-4 congruence obstruction: `4 * b + 6 = 16 * 2 ^ k - 2 * k - 14` holds **if and only if**
`k = 2 * (r + 1)` (`k` positive and even!) and `b = base4Target644 r`. -/
theorem portal_eq_halt_iff_base4_644 (b k : ℕ) :
    4 * b + 6 = 16 * 2 ^ k - 2 * k - 14 ↔ ∃ r : ℕ, k = 2 * (r + 1) ∧ b = base4Target644 r := by
  constructor
  · intro heq
    rcases eq_or_ne k 0 with rfl | hk_pos
    · omega
    · by_cases hk_odd : k % 2 = 1
      · exfalso
        obtain ⟨u, rfl⟩ : ∃ u, k = 2 * u + 1 := ⟨k / 2, by omega⟩
        have hpow_split : 16 * 2 ^ (2 * u + 1) = 32 * 2 ^ (2 * u) := by
          rw [pow_succ]; ring
        have h16 := sixteen_pow2_ge (2 * u + 1)
        rw [hpow_split] at heq h16
        omega
      · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * (r + 1) := ⟨k / 2 - 1, by omega⟩
        refine ⟨r, rfl, ?_⟩
        have hpow4 : 2 ^ (2 * (r + 1)) = 4 ^ (r + 1) := by
          rw [pow_mul]
          rfl
        have hge4 := four_mul_pow4_succ_ge r
        unfold base4Target644
        rw [hpow4] at heq
        omega
  · rintro ⟨r, rfl, rfl⟩
    have hpow4 : 2 ^ (2 * (r + 1)) = 4 ^ (r + 1) := by
      rw [pow_mul]
      rfl
    have hge4 := four_mul_pow4_succ_ge r
    unfold base4Target644
    rw [hpow4]
    omega

/-- Forward halting witness: `.E (base4Target644 r) (2 * base4Target644 r + 1)` reaches the halting
state `.E (casB644 (2 * (r + 1))) (2 * casB644 (2 * (r + 1)) + 2)` in `2 * r + 3` steps and halts on
step `2 * r + 4`. -/
theorem base4Target644_halts (r : ℕ) :
    let k := 2 * (r + 1)
    let b := base4Target644 r
    CollatzReachesIn highLevelNext (1 + k) (.E b (2 * b + 1))
      (.E (casB644 k) (2 * casB644 k + 2)) ∧
    highLevelNext (.E (casB644 k) (2 * casB644 k + 2)) = none := by
  intro k b
  have hportal : CollatzReachesIn highLevelNext 1 (.E b (2 * b + 1)) (.E 0 (4 * b + 6)) :=
    reachesIn_single_644 (portal_step_644 b)
  have heq : 4 * b + 6 = 16 * 2 ^ k - 2 * k - 14 :=
    (portal_eq_halt_iff_base4_644 b k).mpr ⟨r, rfl, rfl⟩
  have hsum : (2 * casB644 k + 2) + casSum644 k = 4 * b + 6 := by
    rw [heq]
    unfold casB644 casSum644 casSum746
    have h4 := four_mul_pow2_ge k
    omega
  have hcas := cas644_chain k (2 * casB644 k + 2)
  rw [hsum] at hcas
  refine ⟨reachesIn_trans_644 hportal hcas, ?_⟩
  have hgt : ¬ (casB644 k > (2 * casB644 k + 2) / 2) := by omega
  have h3 : 2 * casB644 k + 2 + 1 - 2 * casB644 k = 3 := by omega
  dsimp [highLevelNext]
  simp only [hgt, ↓reduceIte, h3]
  rfl

/-- If `b ≠ base4Target644 r` for all `r : ℕ`, then `.E b (2 * b + 1)` (even if it hits a secondary
`rem = 1` reload!) always exits back into the shielded odd-`d` sector without halting. -/
theorem portal_exits_odd_of_ne_base4Target (b : ℕ) (hne : ∀ r, b ≠ base4Target644 r) :
    ∃ t b' d', t ≥ 2 ∧ d' % 2 = 1 ∧
      CollatzReachesIn highLevelNext t (.E b (2 * b + 1)) (.E b' d') := by
  have hstep0 : CollatzReachesIn highLevelNext 1 (.E b (2 * b + 1)) (.E 0 (4 * b + 6)) :=
    reachesIn_single_644 (portal_step_644 b)
  have hno_halt : ∀ m, 4 * b + 6 ≠ 16 * 2 ^ m - 2 * m - 14 := by
    intro m hm
    obtain ⟨r, _, hb⟩ := (portal_eq_halt_iff_base4_644 b m).mp hm
    exact hne r hb
  by_cases hrel : ∃ k, 4 * b + 6 = 16 * 2 ^ k - 2 * k - 16
  · obtain ⟨k, hk_eq⟩ := hrel
    have hk_ge1 : k ≥ 1 := by
      rcases eq_or_ne k 0 with rfl | hk_pos <;> omega
    have hsum_k : 2 * casB644 k + casSum644 k = 4 * b + 6 := by
      rw [hk_eq]
      unfold casB644 casSum644 casSum746
      have h4 := four_mul_pow2_ge k
      omega
    have hcas1 := cas644_chain k (2 * casB644 k)
    rw [hsum_k] at hcas1
    have hrel_step : CollatzReachesIn highLevelNext 1
        (.E (casB644 k) (2 * casB644 k)) (.E 0 (16 * 2 ^ k - 12)) := by
      apply reachesIn_single_644
      have hgt : ¬ (casB644 k > (2 * casB644 k) / 2) := by omega
      have hle : 2 * casB644 k + 1 - 2 * casB644 k ≤ 2 := by omega
      have hp := pow2_ge_one k
      dsimp [highLevelNext]
      simp only [hgt, ↓reduceIte, hle, Option.some.injEq, HighLevelState.E.injEq, true_and]
      unfold casB644
      omega
    have hsafe1 : ∀ m, 16 * 2 ^ k - 12 ≠ 16 * 2 ^ m - 2 * m - 14 :=
      fun m => (reload_safe_644 hk_ge1 m).1
    have hsafe2 : ∀ m, 16 * 2 ^ k - 12 ≠ 16 * 2 ^ m - 2 * m - 16 :=
      fun m => (reload_safe_644 hk_ge1 m).2
    have hev_rel : (16 * 2 ^ k - 12) % 2 = 0 := by
      have h16 := sixteen_pow2_ge k
      omega
    obtain ⟨t₂, b', d', ht₂_pos, hd'_odd, hcas2⟩ :=
      even_cascade_exits_odd_of_safe_644 (16 * 2 ^ k - 12) 0 (16 * 2 ^ k - 12) hev_rel
        (by simp [casSum644, casSum746]) hsafe1 hsafe2
    have hb0 : casB644 0 = 0 := by simp [casB644]
    rw [hb0] at hcas2
    have htot := reachesIn_trans_644
      (reachesIn_trans_644 (reachesIn_trans_644 hstep0 hcas1) hrel_step) hcas2
    exact ⟨((1 + k) + 1) + t₂, b', d', by omega, hd'_odd, htot⟩
  · push Not at hrel
    obtain ⟨t₁, b', d', ht₁_pos, hd'_odd, hcas1⟩ :=
      even_cascade_exits_odd_of_safe_644 (4 * b + 6) 0 (4 * b + 6) (by omega)
        (by simp [casSum644, casSum746]) hno_halt hrel
    have hb0 : casB644 0 = 0 := by simp [casB644]
    rw [hb0] at hcas1
    exact ⟨1 + t₁, b', d', by omega, hd'_odd, reachesIn_trans_644 hstep0 hcas1⟩

private theorem no_halt_within_reachesIn_644 : ∀ {m t : ℕ} {s₁ s₂ sh : HighLevelState},
    CollatzReachesIn highLevelNext m s₁ s₂ →
    t < m →
    CollatzReachesIn highLevelNext t s₁ sh →
    highLevelNext sh ≠ none
  | 0, _, _, _, _, _, ht, _, _ => by omega
  | m + 1, 0, s₁, s₂, sh, hm, _, ht, hnone => by
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht
    unfold CollatzReachesIn at hm
    rw [Function.iterate_succ_apply, Option.bind_some, hnone, iterate_bind_hl644_none] at hm
    cases hm
  | m + 1, t + 1, s₁, s₂, sh, hm, hlt, ht, hnone => by
    unfold CollatzReachesIn at hm ht
    rw [Function.iterate_succ_apply, Option.bind_some] at hm ht
    cases hs : highLevelNext s₁ with
    | none =>
      rw [hs, iterate_bind_hl644_none] at hm
      cases hm
    | some smid =>
      rw [hs] at hm ht
      exact no_halt_within_reachesIn_644 hm (by omega) ht hnone

private theorem split_reachesIn_644 : ∀ {m t : ℕ} {s₁ s₂ sh : HighLevelState},
    CollatzReachesIn highLevelNext m s₁ s₂ →
    m ≤ t →
    CollatzReachesIn highLevelNext t s₁ sh →
    CollatzReachesIn highLevelNext (t - m) s₂ sh := by
  intro m t s₁ s₂ sh hm hle ht
  unfold CollatzReachesIn at hm ht ⊢
  have hsplit : t = (t - m) + m := by omega
  rw [hsplit, Function.iterate_add_apply, hm] at ht
  exact ht

/-- Any halting trajectory starting from an odd-`d` state `.E b d` (`d % 2 = 1`) must visit a
base-4 portal state `.E (base4Target644 r) (2 * base4Target644 r + 1)` for some `r : ℕ`. -/
theorem odd_halt_reaches_base4Target (t : ℕ) : ∀ {b d : ℕ} {sh : HighLevelState},
    d % 2 = 1 →
    CollatzReachesIn highLevelNext t (.E b d) sh →
    highLevelNext sh = none →
    ∃ r : ℕ, CollatzReachesStar highLevelNext (.E b d)
      (.E (base4Target644 r) (2 * base4Target644 r + 1)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro b d sh hd_odd hreach hnone
    rcases eq_or_ne t 0 with rfl | ht_pos
    · simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at hreach
      subst hreach
      exfalso
      dsimp [highLevelNext] at hnone
      split_ifs at hnone
      omega
    · by_cases hportal : d = 2 * b + 1
      · subst hportal
        by_cases hex : ∃ r, b = base4Target644 r
        · obtain ⟨r, rfl⟩ := hex
          exact ⟨r, ⟨0, rfl⟩⟩
        · push Not at hex
          obtain ⟨m, b', d', hm_ge2, hd'_odd, hcycle⟩ := portal_exits_odd_of_ne_base4Target b hex
          by_cases hlt : t < m
          · exact False.elim (no_halt_within_reachesIn_644 hcycle hlt hreach hnone)
          · have hrem := split_reachesIn_644 hcycle (by omega) hreach
            obtain ⟨r, ⟨k, hk⟩⟩ := ih (t - m) (by omega) hd'_odd hrem hnone
            exact ⟨r, ⟨m + k, reachesIn_trans_644 hcycle hk⟩⟩
      · obtain ⟨b', d', hstep, hd'_odd⟩ := odd_d_step_644 hd_odd hportal
        have h1 := reachesIn_single_644 hstep
        have hrem := split_reachesIn_644 h1 (by omega) hreach
        obtain ⟨r, ⟨k, hk⟩⟩ := ih (t - 1) (by omega) hd'_odd hrem hnone
        exact ⟨r, ⟨1 + k, reachesIn_trans_644 h1 hk⟩⟩

private theorem iterate_eq_none_extract_644 : ∀ {n : ℕ} {s₀ : HighLevelState},
    ((Option.bind · highLevelNext)^[n] (some s₀)).isNone →
    ∃ sh, CollatzReachesStar highLevelNext s₀ sh ∧ highLevelNext sh = none
  | 0, _, h => by simp at h
  | n + 1, s₀, h => by
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hs : highLevelNext s₀ with _ | s₁
    · exact ⟨s₀, ⟨0, rfl⟩, hs⟩
    · rw [hs] at h
      obtain ⟨sh, ⟨k, hk⟩, hnone⟩ := iterate_eq_none_extract_644 h
      exact ⟨sh, ⟨1 + k, reachesIn_trans_644 (reachesIn_single_644 hs) hk⟩, hnone⟩

private theorem collatzHalts_iff_reaches_none_644 :
    CollatzHalts highLevelNext highLevelStart ↔
      ∃ sh, CollatzReachesStar highLevelNext highLevelStart sh ∧
        highLevelNext sh = none := by
  constructor
  · rintro ⟨n, hn⟩
    exact iterate_eq_none_extract_644 hn
  · rintro ⟨sh, ⟨m, hm⟩, hnone⟩
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply', hm, Option.bind_some, hnone]
    rfl

/-- **Theorem (`THM-644-BASE4TARGET-HALT`)**:
Holdout #644 halts from the blank tape if and only if its high-level acceleration reaches a pure
**base-4** portal configuration `.E (4 * 4 ^ (r + 1) - r - 6) (2 * (4 * 4 ^ (r + 1) - r - 6) + 1)`
for some `r : ℕ`. -/
theorem isHalt_644_iff_reaches_base4Target :
    IsHalt target ↔
      ∃ r : ℕ, CollatzReachesStar highLevelNext highLevelStart
        (.E (base4Target644 r) (2 * base4Target644 r + 1)) := by
  rw [IsValidAcceleration.isHalt_iff_constructive is_valid_highLevel_acceleration,
    collatzHalts_iff_reaches_none_644]
  constructor
  · rintro ⟨sh, ⟨t, ht⟩, hnone⟩
    exact odd_halt_reaches_base4Target t (b := 0) (d := 1) (by decide) ht hnone
  · rintro ⟨r, ⟨k, hk⟩⟩
    obtain ⟨hcas, hnone⟩ := base4Target644_halts r
    exact ⟨_, ⟨k + (1 + 2 * (r + 1)), reachesIn_trans_644 hk hcas⟩, hnone⟩

/-- **Theorem (`THM-644-BASE4TARGET-NONHALT`)**:
Holdout #644 never halts from the blank tape if and only if every reachable portal state
`.E b (2 * b + 1)` avoids the pure base-4 sequence `b = 4 * 4 ^ (r + 1) - r - 6`. -/
theorem isDoesNotHalt_644_iff_avoids_base4Target :
    IsDoesNotHalt target ↔
      ∀ r : ℕ, ¬ CollatzReachesStar highLevelNext highLevelStart
        (.E (base4Target644 r) (2 * base4Target644 r + 1)) := by
  rw [IsValidAcceleration.isDoesNotHalt_iff is_valid_highLevel_acceleration,
    ← IsValidAcceleration.isHalt_iff_constructive is_valid_highLevel_acceleration,
    isHalt_644_iff_reaches_base4Target]
  push Not
  rfl

end Holdout644

end Holdout623.RelatedCryptids
