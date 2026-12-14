import Holdout116.HaltSet

namespace Holdout116

open BusyBeaver BusyBeaver.M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE

theorem c0_reflect (a m : ℕ) :
    highLevelNext (.C0 (a + m + 5) (2 * m + 2)) = highLevelNext (.C0 (a + 2) (4 * m + 8)) := by
  have h1 : highLevelNext (.C0 (a + m + 5) (2 * m + 2)) = evalM ((a + 3) + m) 0 (1 + 2 * m) 0 false := by
    simp only [highLevelNext, evalCPos]
    simp
    congr 1 <;> omega
  have h2 := evalM_bulk (a + 3) m 0 1 0 false
  rw [Nat.zero_add] at h2
  have h3 : highLevelNext (.C0 (a + 2) (4 * m + 8)) = evalM a 0 (4 * m + 7) 0 false := by
    simp only [highLevelNext, evalCPos]
    simp
  rw [h1, h2, h3, evalM]
  simp
  congr 1
  omega

theorem c1_reflect (a m c : ℕ) :
    highLevelNext (.C1 (a + m + 5) (2 * m + 2) (c + 1)) =
      highLevelNext (.C1 (a + 2) (4 * m + 8) (c + 1)) := by
  have h1 : highLevelNext (.C1 (a + m + 5) (2 * m + 2) (c + 1)) =
      evalM ((a + 3) + m) 0 (1 + 2 * m) (c + 1) true := by
    simp only [highLevelNext, evalCPos]
    simp
    congr 1 <;> omega
  have h2 := evalM_bulk (a + 3) m 0 1 (c + 1) true
  rw [Nat.zero_add] at h2
  have h3 : highLevelNext (.C1 (a + 2) (4 * m + 8) (c + 1)) = evalM a 0 (4 * m + 7) (c + 1) true := by
    simp only [highLevelNext, evalCPos]
    simp
  rw [h1, h2, h3, evalM]
  simp
  congr 1
  omega

theorem c0_push (a m : ℕ) :
    highLevelNext (.C0 (a + m + 8) (2 * m + 1)) = highLevelNext (.C1 (a + 2) 4 (2 * m + 5)) := by
  have h1 : highLevelNext (.C0 (a + m + 8) (2 * m + 1)) = evalM ((a + 6) + m) 0 (2 * m) 0 false := by
    simp only [highLevelNext, evalCPos]
    simp
    congr 1; omega
  have h2 := evalM_bulk (a + 6) m 0 0 0 false
  rw [Nat.zero_add] at h2
  have h3 : highLevelNext (.C1 (a + 2) 4 (2 * m + 5)) = evalM a 0 3 (2 * m + 5) true := by
    simp only [highLevelNext, evalCPos]
    simp
  rw [h1, h2, h3, evalM]
  simp

theorem c1_pop (a m c : ℕ) :
    highLevelNext (.C1 (a + m + 5) (2 * m + 1) (c + 1)) =
      highLevelNext (.C0 (a + 2) (4 * m + 2 * c + 10)) := by
  have h1 : highLevelNext (.C1 (a + m + 5) (2 * m + 1) (c + 1)) =
      evalM ((a + 3) + m) 0 (2 * m) (c + 1) true := by
    simp only [highLevelNext, evalCPos]
    simp
    congr 1; omega
  have h2 := evalM_bulk (a + 3) m 0 0 (c + 1) true
  rw [Nat.zero_add] at h2
  have h3 : highLevelNext (.C0 (a + 2) (4 * m + 2 * c + 10)) = evalM a 0 (4 * m + 2 * c + 9) 0 false := by
    simp only [highLevelNext, evalCPos]
    simp
  rw [h1, h2, h3, evalM]
  simp
  congr 1
  omega

end Holdout116
