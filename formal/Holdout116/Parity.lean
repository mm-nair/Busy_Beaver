import Holdout116.Micro

namespace Holdout116

open BusyBeaver BusyBeaver.M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE

def OddLow : Option HighLevelState → Prop
  | some (.C0 a b) => b % 2 = 1 → a = 0
  | _ => True

theorem oddLow_c0_zero (b : ℕ) : OddLow (some (.C0 0 b)) := by simp [OddLow]

theorem oddLow_c0_even (a b : ℕ) (h : b % 2 = 0) : OddLow (some (.C0 a b)) := by
  simp [OddLow]; omega

theorem oddLow_c1 (a b c : ℕ) : OddLow (some (.C1 a b c)) := by simp [OddLow]

theorem oddLow_none : OddLow none := by simp [OddLow]

theorem evalR_oddLow_true (a b c : ℕ) (hc : c ≠ 0) : OddLow (evalR a b c true) := by
  unfold evalR
  split_ifs <;> simp_all [OddLow]

theorem evalS_oddLow_true (a b c : ℕ) (hc : c ≠ 0) : OddLow (evalS a b c true) := by
  unfold evalS
  split_ifs
  · simp [OddLow]
  · simp [OddLow]
  · simp_all
  · simp [OddLow]
  · exact evalR_oddLow_true _ _ _ hc

theorem evalR_oddLow_false_odd (a b c : ℕ) (hb : b % 2 = 1) : OddLow (evalR a b c false) := by
  unfold evalR
  split_ifs <;> first | (simp [OddLow]; done) | (simp at *; done) | (simp [OddLow]; omega)

theorem evalS_oddLow_false_odd (a b c : ℕ) (hb : b % 2 = 1) : OddLow (evalS a b c false) := by
  unfold evalS
  split_ifs <;> first | omega | (simp [OddLow]; done) | (simp at *) |
    exact evalR_oddLow_false_odd _ _ _ (by omega)


theorem evalM_oddLow_false_odd (k : ℕ) : ∀ (u b c : ℕ), b % 2 = 1 → OddLow (evalM k u b c false) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u b c hb
    rcases k with _ | k
    · rw [evalM]; simp only [ite_true]; exact evalS_oddLow_false_odd _ _ _ (by omega)
    · rcases b with _ | _ | b
      · omega
      · rw [evalM]
        rcases k with _ | _ | k
        · simp [OddLow]
        · simp; exact evalS_oddLow_false_odd _ _ _ (by omega)
        · simp; exact ih k (by omega) _ _ _ (by omega)
      · rw [evalM]; simp; exact ih k (by omega) _ _ _ (by omega)

theorem evalM_oddLow_true (k : ℕ) : ∀ (u b c : ℕ), c ≠ 0 → OddLow (evalM k u b c true) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u b c hc
    rcases k with _ | k
    · rw [evalM]; simp only [ite_true]; exact evalS_oddLow_true _ _ _ hc
    · rcases b with _ | _ | b
      · rw [evalM]
        rcases k with _ | _ | k
        · simp [OddLow]
        · simp; exact evalS_oddLow_false_odd _ _ _ (by omega)
        · simp; exact evalM_oddLow_false_odd k _ _ _ (by omega)
      · rw [evalM]
        rcases k with _ | _ | k
        · simp [OddLow, hc]
        · simp [hc]; exact evalS_oddLow_true _ _ _ hc
        · simp [hc]; exact ih k (by omega) _ _ _ hc
      · rw [evalM]; simp; exact ih k (by omega) _ _ _ hc

theorem evalM_c0_odd_even (k : ℕ) : ∀ (u b c a' b' : ℕ), evalM k u b c false = some (.C0 a' b') →
    b % 2 = 0 → b' % 2 = 1 → a' = 0 ∨ (a' = u + 2 * k + 6 ∧ b = b' + 2 * k + 5) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u b c a' b' h hb hb'
    rcases k with _ | k
    · rw [evalM] at h
      simp only [ite_true] at h
      rcases b with _ | _ | b
      · simp [evalS] at h; omega
      · omega
      · simp [evalS] at h
        rcases b with _ | _ | _ | b
        · simp [evalR] at h; omega
        · omega
        · simp [evalR] at h
        · simp [evalR] at h; omega
    · rcases b with _ | _ | b
      · rw [evalM] at h
        rcases k with _ | _ | _ | _ | _ | k
        · simp at h
        · simp at h
        · simp at h
        · simp at h
        · simp [evalS, evalR] at h
        · simp at h
          have := evalM_oddLow_true k 0 3 (u + 5) (by omega)
          rw [h] at this
          exact Or.inl (this hb')
      · omega
      · rw [evalM] at h
        simp at h
        rcases ih k (by omega) _ _ _ _ _ h (by omega) hb' with h1 | h1
        · exact Or.inl h1
        · right; omega


theorem evalW_oddLow_true (k b c : ℕ) (hc : c ≠ 0) : OddLow (evalW k b c true) := by
  unfold evalW
  split_ifs <;> first | (simp [OddLow]; done) | (simp_all; done) | exact evalS_oddLow_true _ _ _ hc |
    exact evalM_oddLow_true _ _ _ _ hc

theorem evalCPos_oddLow_true (a b c : ℕ) (hc : c ≠ 0) : OddLow (evalCPos a b c true) := by
  unfold evalCPos
  split_ifs <;> first | (simp_all; done) | exact evalS_oddLow_true _ _ _ hc |
    exact evalM_oddLow_true _ _ _ _ hc | exact evalW_oddLow_true _ _ _ hc

theorem c1_oddLow (a b c : ℕ) (hc : c ≠ 0) : OddLow (highLevelNext (.C1 a b c)) := by
  simp only [highLevelNext]
  split_ifs <;> first | (simp [OddLow]; done) | (simp_all; done) | exact evalCPos_oddLow_true _ _ _ hc

theorem c0_odd_pred (a b a' b' : ℕ) (h : highLevelNext (.C0 a b) = some (.C0 a' b'))
    (hb' : b' % 2 = 1) (ha' : a' ≠ 0) :
    (1 ≤ a ∧ a' = 2 * a + 2 ∧ b = b' + 2 * a + 2) ∨ (a' = 6 ∧ a = 0 ∧ b = b' + 8) := by
  rcases a with _ | _ | x
  · rcases b with _ | _ | b
    · simp [highLevelNext, evalCPos, evalM, evalS] at h
      omega
    · simp [highLevelNext] at h
    · rcases b with _ | b
      · simp [highLevelNext, evalCPos, evalW] at h
        omega
      · have h2 : evalM 0 0 b 0 false = some (.C0 a' b') := by
          simpa [highLevelNext, evalCPos] using h
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · rcases evalM_c0_odd_even 0 0 b 0 a' b' h2 hb hb' with h3 | h3
          · omega
          · right; omega
        · have := evalM_oddLow_false_odd 0 0 b 0 hb
          rw [h2] at this
          exact absurd (this hb') ha'
  · rcases b with _ | b
    · simp [highLevelNext, evalCPos, evalS] at h
      omega
    · have h2 : evalR 1 b 0 false = some (.C0 a' b') := by
        simpa [highLevelNext, evalCPos, evalS] using h
      rcases b with _ | _ | _ | b
      · simp [evalR] at h2; omega
      · simp [evalR] at h2; omega
      · simp [evalR] at h2
      · simp [evalR] at h2; left; omega
  · rcases b with _ | b
    · have h2 : evalW x 2 0 false = some (.C0 a' b') := by
        simpa [highLevelNext, evalCPos] using h
      rcases x with _ | _ | x
      · simp [evalW] at h2; omega
      · simp [evalW, evalS, evalR] at h2; omega
      · have h3 : evalM x 0 3 0 false = some (.C0 a' b') := by simpa [evalW] using h2
        have := evalM_oddLow_false_odd x 0 3 0 (by omega)
        rw [h3] at this
        exact absurd (this hb') ha'
    · have h2 : evalM x 0 b 0 false = some (.C0 a' b') := by
        simpa [highLevelNext, evalCPos] using h
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · rcases evalM_c0_odd_even x 0 b 0 a' b' h2 hb hb' with h3 | h3
        · omega
        · left; omega
      · have := evalM_oddLow_false_odd x 0 b 0 hb
        rw [h2] at this
        exact absurd (this hb') ha'


theorem chainA_succ_zero (i : ℕ) : chainA (i + 1) 0 = 2 * chainA i 0 + 2 := by
  have h1 := chainA_closed (i + 1) 0
  have h2 := chainA_closed i 0
  rw [pow_succ] at h1
  simp only [Nat.zero_add] at h1 h2
  nlinarith

theorem chainSum_succ_zero (i : ℕ) : chainSum (i + 1) 0 = chainSum i 0 + 2 * chainA i 0 + 2 := by
  have h1 := chainSum_closed (i + 1) 0
  have h2 := chainSum_closed i 0
  have h3 := chainA_closed i 0
  rw [pow_succ 2 (i + 1), pow_succ 2 i] at h1
  rw [pow_succ 2 i] at h2
  simp only [Nat.zero_add] at h1 h2 h3
  linarith

theorem odd_c0_origin (n : ℕ) : ∀ a b,
    (Option.bind · highLevelNext)^[n] (some highLevelStart) = some (.C0 a b) → b % 2 = 1 → a ≠ 0 →
      ∃ m i B, (Option.bind · highLevelNext)^[m] (some highLevelStart) = some (.C0 0 (B + 2)) ∧
        a = chainA (i + 1) 0 ∧ B = chainSum (i + 1) 0 + b := by
  induction n with
  | zero =>
    intro a b h hb ha
    simp [highLevelStart] at h
    omega
  | succ n ih =>
    intro a b h hb ha
    rw [Function.iterate_succ_apply'] at h
    cases hp : (Option.bind · highLevelNext)^[n] (some highLevelStart) with
    | none => rw [hp] at h; simp at h
    | some p =>
      rw [hp] at h
      have hstep : highLevelNext p = some (.C0 a b) := h
      cases p with
      | C0 x y =>
        rcases c0_odd_pred x y a b hstep hb ha with ⟨hx, hax, hy⟩ | ⟨ha6, hx0, hy⟩
        · obtain ⟨m, i, B, hm, hxi, hB⟩ := ih x y hp (by omega) (by omega)
          refine ⟨m, i + 1, B, hm, ?_, ?_⟩
          · rw [chainA_succ_zero (i + 1)]; omega
          · rw [chainSum_succ_zero (i + 1)]; omega
        · subst hx0
          refine ⟨n, 0, b + 6, ?_, ?_, ?_⟩
          · rw [hp, hy]
          · simp [chainA]; omega
          · simp [chainSum]; omega
      | C1 x y z =>
        have hg := reachable_good n _ hp
        have := c1_oddLow x y z hg
        rw [hstep] at this
        exact absurd (this hb) ha

theorem collatzHalts_of_reach {s s' : HighLevelState} {m : ℕ}
    (h : (Option.bind · highLevelNext)^[m] (some s) = some s')
    (h' : CollatzHalts highLevelNext s') : CollatzHalts highLevelNext s := by
  obtain ⟨k, hk⟩ := h'
  refine ⟨k + m, ?_⟩
  rw [Function.iterate_add_apply, h]
  exact hk

theorem isHalt_iff_odd_chain_start :
    IsHalt target ↔ ∃ m, (Option.bind · highLevelNext)^[m] (some highLevelStart) = some (.C0 0 1) ∨
      ∃ i, (Option.bind · highLevelNext)^[m] (some highLevelStart) =
        some (.C0 0 (2 ^ (i + 4) - 2 * i - 9)) := by
  constructor
  · intro hh
    obtain ⟨n, a, b, h, hab⟩ := isHalt_iff_reach_halt_pair.mp hh
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst ha hb; exact ⟨n, Or.inl h⟩
    · subst ha hb; exact ⟨n, Or.inr ⟨0, by norm_num; exact h⟩⟩
    · subst ha hb
      obtain ⟨m, i, B, _, hA, _⟩ := odd_c0_origin n 1 3 h (by norm_num) (by norm_num)
      have := chainA_ge_two (i + 1) 0
      omega
    · obtain ⟨m, i, B, hm, hA, hB⟩ := odd_c0_origin n a b h (by omega) (by omega)
      have h1 := chainA_closed (i + 1) 0
      have h2 := chainSum_closed (i + 1) 0
      have hp1 : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by rw [pow_succ]; ring
      have hp2 : 2 ^ (i + 1 + 4) = 16 * 2 ^ (i + 1) := by
        rw [show i + 1 + 4 = (i + 1) + 4 by rfl, pow_add]; norm_num; ring
      simp only [Nat.zero_add] at h1 h2
      have hB2 : B + 2 = 2 ^ (i + 1 + 4) - 2 * (i + 1) - 9 := by
        rw [hp1] at h2
        rw [hp2]
        omega
      exact ⟨m, Or.inr ⟨i + 1, by rw [← hB2]; exact hm⟩⟩
  · rintro ⟨m, h | ⟨i, h⟩⟩
    · rw [isHalt_iff_highLevel_acceleration]
      exact collatzHalts_of_iter h (by simp [highLevelNext])
    · rw [isHalt_iff_highLevel_acceleration]
      exact collatzHalts_of_reach h (halts_from_chain_start i)

end Holdout116
