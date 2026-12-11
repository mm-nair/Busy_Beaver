import Holdout116.Chain

namespace Holdout116

open BusyBeaver BusyBeaver.M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE

def GoodC : HighLevelState → Prop
  | .C0 _ _ => True
  | .C1 _ _ c => c ≠ 0

def Flag (c : ℕ) (d1 : Bool) : Prop := d1 = true → c ≠ 0

theorem flag_false (c : ℕ) : Flag c false := by simp [Flag]

theorem flag_succ (c : ℕ) (d1 : Bool) : Flag (c + 1) d1 := by simp [Flag]

theorem flag_of_ne {c : ℕ} (h : c ≠ 0) (d1 : Bool) : Flag c d1 := fun _ => h

theorem evalR_good (a b c : ℕ) (d1 : Bool) (h : Flag c d1) :
    ∀ t, evalR a b c d1 = some t → GoodC t := by
  intro t ht
  unfold evalR at ht
  cases d1 <;> simp only [Flag] at h <;> split_ifs at ht <;> simp at ht <;> subst ht <;>
    simp [GoodC] <;> simp_all

theorem evalS_good (a b c : ℕ) (d1 : Bool) (h : Flag c d1) :
    ∀ t, evalS a b c d1 = some t → GoodC t := by
  intro t ht
  unfold evalS at ht
  cases d1 <;> split_ifs at ht <;>
    first
    | exact evalR_good _ _ _ _ h t ht
    | exact evalR_good _ _ _ _ (flag_false _) t ht
    | (simp at ht; subst ht; simp [GoodC] <;> simp_all [Flag])

theorem evalM_good (k : ℕ) : ∀ (u b c : ℕ) (d1 : Bool), Flag c d1 →
    ∀ t, evalM k u b c d1 = some t → GoodC t := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u b c d1 h t ht
    rw [evalM] at ht
    simp only [] at ht
    split_ifs at ht <;>
      first
      | exact evalS_good _ _ _ _ h t ht
      | exact evalS_good _ _ _ _ (flag_false _) t ht
      | exact evalS_good _ _ _ _ (flag_succ _ _) t ht
      | exact ih _ (by omega) _ _ _ _ h t ht
      | exact ih _ (by omega) _ _ _ _ (flag_false _) t ht
      | exact ih _ (by omega) _ _ _ _ (flag_succ _ _) t ht
      | (simp at ht; subst ht; simp [GoodC] <;> simp_all [Flag])
      | (exact evalS_good _ _ _ _ (flag_of_ne (by simp_all [Flag]) _) t ht)
      | (exact ih _ (by omega) _ _ _ _ (flag_of_ne (by simp_all [Flag]) _) t ht)

theorem evalW_good (k b c : ℕ) (d1 : Bool) (h : Flag c d1) :
    ∀ t, evalW k b c d1 = some t → GoodC t := by
  intro t ht
  unfold evalW at ht
  split_ifs at ht <;>
    first
    | exact evalS_good _ _ _ _ h t ht
    | exact evalM_good _ _ _ _ _ h t ht
    | (cases d1 <;> simp at ht <;> subst ht <;> simp [GoodC] <;> simp_all [Flag])

theorem evalCPos_good (a b c : ℕ) (d1 : Bool) (h : Flag c d1) :
    ∀ t, evalCPos a b c d1 = some t → GoodC t := by
  intro t ht
  unfold evalCPos at ht
  split_ifs at ht <;>
    first
    | exact evalS_good _ _ _ _ h t ht
    | exact evalS_good _ _ _ _ (flag_false _) t ht
    | exact evalM_good _ _ _ _ _ h t ht
    | exact evalM_good _ _ _ _ _ (flag_false _) t ht
    | exact evalW_good _ _ _ _ h t ht

theorem highLevelNext_good (s : HighLevelState) (hs : GoodC s) :
    ∀ t, highLevelNext s = some t → GoodC t := by
  intro t ht
  rcases s with ⟨a, b⟩ | ⟨a, b, c⟩
  · simp only [highLevelNext] at ht
    split_ifs at ht <;> first
      | exact evalCPos_good _ _ _ _ (flag_false _) t ht
      | simp at ht
  · simp only [GoodC] at hs
    simp only [highLevelNext] at ht
    split_ifs at ht <;> first
      | exact evalCPos_good _ _ _ _ (flag_of_ne hs _) t ht
      | (simp at ht; subst ht; simp [GoodC])
      | simp at ht

theorem reachable_good (n : ℕ) : ∀ s, (Option.bind · highLevelNext)^[n] (some highLevelStart) = some s →
    GoodC s := by
  induction n with
  | zero => intro s h; simp [highLevelStart] at h; subst h; simp [GoodC]
  | succ n ih =>
    intro s h
    rw [Function.iterate_succ_apply'] at h
    cases hp : (Option.bind · highLevelNext)^[n] (some highLevelStart) with
    | none => rw [hp] at h; simp at h
    | some p =>
      rw [hp] at h
      exact highLevelNext_good p (ih p hp) s h

theorem evalR_odd_false (a b c : ℕ) (hb : b % 2 = 1) : evalR a b c false ≠ none := by
  unfold evalR
  split_ifs <;> simp_all <;> omega

theorem evalS_odd_false (a b c : ℕ) (hb : b % 2 = 1) : evalS a b c false ≠ none := by
  unfold evalS
  split_ifs <;> first
    | exact evalR_odd_false _ _ _ (by omega)
    | simp_all
    | omega

theorem evalR_true (a b c : ℕ) (hc : c ≠ 0) : evalR a b c true ≠ none := by
  unfold evalR
  split_ifs <;> simp_all

theorem evalS_true (a b c : ℕ) (hc : c ≠ 0) : evalS a b c true ≠ none := by
  unfold evalS
  split_ifs <;> first | exact evalR_true _ _ _ hc | simp_all

theorem evalM_odd_false (k : ℕ) : ∀ (u b c : ℕ), b % 2 = 1 → evalM k u b c false ≠ none := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u b c hb
    rw [evalM]
    simp only []
    split_ifs <;>
      first
      | omega
      | exact evalS_odd_false _ _ _ hb
      | exact evalS_odd_false _ _ _ (by omega)
      | exact evalS_true _ _ _ (by omega)
      | exact ih _ (by omega) _ _ _ (by omega)
      | simp_all

theorem evalM_true_aux (k : ℕ) : ∀ (u b c : ℕ), c ≠ 0 → evalM k u b c true ≠ none := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u b c hc
    rw [evalM]
    simp only []
    split_ifs <;>
      first
      | exact evalS_true _ _ _ hc
      | exact evalS_odd_false _ _ _ (by omega)
      | exact evalM_odd_false _ _ _ _ (by omega)
      | exact ih _ (by omega) _ _ _ hc
      | simp_all

theorem evalW_true (k b c : ℕ) (hc : c ≠ 0) : evalW k b c true ≠ none := by
  unfold evalW
  split_ifs <;> first | exact evalS_true _ _ _ hc | exact evalM_true_aux _ _ _ _ hc | simp

theorem evalCPos_true (a b c : ℕ) (hc : c ≠ 0) : evalCPos a b c true ≠ none := by
  unfold evalCPos
  split_ifs <;> first
    | exact evalS_true _ _ _ hc
    | exact evalM_true_aux _ _ _ _ hc
    | exact evalW_true _ _ _ hc
    | simp_all

theorem c1_never_halts (a b c : ℕ) (hc : c ≠ 0) : highLevelNext (.C1 a b c) ≠ none := by
  simp only [highLevelNext]
  split_ifs <;> first | exact evalCPos_true _ _ _ hc | simp_all

theorem halt_only_at_c0 (n : ℕ) (s : HighLevelState)
    (h : (Option.bind · highLevelNext)^[n] (some highLevelStart) = some s)
    (hn : highLevelNext s = none) : ∃ a b, s = .C0 a b := by
  rcases s with ⟨a, b⟩ | ⟨a, b, c⟩
  · exact ⟨a, b, rfl⟩
  · have hg := reachable_good n _ h
    simp only [GoodC] at hg
    exact absurd hn (c1_never_halts a b c hg)

theorem collatzHalts_iff_reach_none (s₀ : HighLevelState) :
    CollatzHalts highLevelNext s₀ ↔
      ∃ n s, (Option.bind · highLevelNext)^[n] (some s₀) = some s ∧ highLevelNext s = none := by
  constructor
  · intro ⟨N, hN⟩
    have key : ∀ n, (Option.bind · highLevelNext)^[n] (some s₀) = none →
        ∃ n s, (Option.bind · highLevelNext)^[n] (some s₀) = some s ∧ highLevelNext s = none := by
      intro n
      induction n with
      | zero => intro h; exact absurd h (by simp)
      | succ n ih =>
        intro h
        rw [Function.iterate_succ_apply'] at h
        cases hgn : (Option.bind · highLevelNext)^[n] (some s₀) with
        | none => exact ih hgn
        | some s =>
          rw [hgn] at h
          exact ⟨n, s, hgn, h⟩
    exact key N (Option.isNone_iff_eq_none.mp hN)
  · intro ⟨n, s, hn, hs⟩
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', hn]
    simp [hs]

theorem isHalt_iff_reach_c0_halt :
    IsHalt target ↔
      ∃ n a b, (Option.bind · highLevelNext)^[n] (some highLevelStart) = some (.C0 a b) ∧
        highLevelNext (.C0 a b) = none := by
  rw [isHalt_iff_highLevel_acceleration, collatzHalts_iff_reach_none]
  constructor
  · intro ⟨n, s, hn, hs⟩
    obtain ⟨a, b, rfl⟩ := halt_only_at_c0 n s hn hs
    exact ⟨n, a, b, hn, hs⟩
  · intro ⟨n, a, b, hn, hs⟩
    exact ⟨n, _, hn, hs⟩

end Holdout116
