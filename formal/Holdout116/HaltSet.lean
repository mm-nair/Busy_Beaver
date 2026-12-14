import Holdout116.SecondStack

namespace Holdout116

open BusyBeaver BusyBeaver.M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE

theorem evalR_false_none (a b c : ℕ) : evalR a b c false = none ↔ b = 2 := by
  unfold evalR
  split_ifs <;> simp_all

theorem evalS_false_none (a b c : ℕ) : evalS a b c false = none ↔ b = 4 := by
  rcases b with _ | _ | b
  · simp [evalS]
  · simp [evalS]
  · simp only [evalS, show b + 2 ≠ 0 by omega, show b + 2 ≠ 1 by omega, ite_false]
    rw [evalR_false_none]
    omega

theorem evalM_false_none (k : ℕ) : ∀ (u b c : ℕ), evalM k u b c false = none ↔ b = 2 * k + 4 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u b c
    rcases k with _ | k
    · rw [evalM]; simp only [ite_true]; rw [evalS_false_none]
    · rcases b with _ | _ | b
      · rcases k with _ | _ | _ | _ | _ | k
        · rw [evalM]; simp
        · rw [evalM]; simp
        · rw [evalM]; simp
        · rw [evalM]; simp
        · rw [evalM]; simp [evalS, evalR]
        · rw [evalM]; simp
          exact evalM_true_aux _ _ _ _ (by omega)
      · rcases k with _ | _ | k
        · rw [evalM]; simp
        · rw [evalM]; simp
          exact evalS_odd_false _ _ _ (by omega)
        · rw [evalM]; simp
          exact evalM_odd_false _ _ _ _ (by omega)
      · rw [evalM]
        simp only [show k + 1 ≠ 0 by omega, show b + 2 ≠ 0 by omega, show b + 2 ≠ 1 by omega,
          ite_false, Nat.add_sub_cancel]
        rw [ih k (by omega)]
        omega

theorem c0_halt_iff (a b : ℕ) :
    highLevelNext (.C0 a b) = none ↔
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 7) ∨ (a = 1 ∧ b = 3) ∨ (2 ≤ a ∧ b = 2 * a + 1) := by
  rcases a with _ | _ | a
  · rcases b with _ | _ | _ | b
    · simp [highLevelNext, evalCPos, evalM, evalS]
    · simp [highLevelNext]
    · simp [highLevelNext, evalCPos, evalW]
    · simp [highLevelNext, evalCPos]
      rw [evalM_false_none]
      omega
  · rcases b with _ | b
    · simp [highLevelNext, evalCPos, evalS]
    · simp [highLevelNext, evalCPos]
      rw [evalS_false_none]
      omega
  · rcases b with _ | b
    · rcases a with _ | _ | a
      · simp [highLevelNext, evalCPos, evalW]
      · simp [highLevelNext, evalCPos, evalW, evalS, evalR]
      · simp [highLevelNext, evalCPos, evalW]
        exact evalM_odd_false _ _ _ _ (by omega)
    · simp [highLevelNext, evalCPos]
      rw [evalM_false_none]
      omega


theorem isHalt_iff_reach_halt_pair :
    IsHalt target ↔ ∃ n a b, (Option.bind · highLevelNext)^[n] (some highLevelStart) = some (.C0 a b) ∧
      ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 7) ∨ (a = 1 ∧ b = 3) ∨ (2 ≤ a ∧ b = 2 * a + 1)) := by
  rw [isHalt_iff_reach_c0_halt]
  simp only [c0_halt_iff]

end Holdout116
