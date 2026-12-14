import BusyBeaver.BB6.Accelerations.FixedArityReduction.M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE

namespace Holdout116

open BusyBeaver BusyBeaver.M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE

theorem evalM_peel (k u b c : ℕ) (d1 : Bool) :
    evalM (k + 1) u (b + 2) c d1 = evalM k (u + 2) b c d1 := by
  rw [evalM]
  simp

theorem evalM_bulk (k : ℕ) : ∀ (j u b c : ℕ) (d1 : Bool),
    evalM (k + j) u (b + 2 * j) c d1 = evalM k (u + 2 * j) b c d1 := by
  intro j
  induction j with
  | zero => intro u b c d1; simp
  | succ j ih =>
    intro u b c d1
    rw [show k + (j + 1) = (k + j) + 1 by omega, show b + 2 * (j + 1) = (b + 2 * j) + 2 by omega,
      evalM_peel, ih, show u + 2 + 2 * j = u + 2 * (j + 1) by omega]

theorem c0_double (k r : ℕ) :
    highLevelNext (.C0 (k + 2) (2 * k + 6 + r)) = some (.C0 (2 * k + 6) r) := by
  have h1 : highLevelNext (.C0 (k + 2) (2 * k + 6 + r)) =
      evalM k 0 ((r + 5) + 2 * k) 0 false := by
    simp only [highLevelNext, evalCPos]
    simp
    congr 1
    omega
  have h2 := evalM_bulk 0 k 0 (r + 5) 0 false
  rw [Nat.zero_add, Nat.zero_add] at h2
  rw [h1, h2]
  simp [evalM, evalS, evalR]

theorem c0_halt_edge (k : ℕ) :
    highLevelNext (.C0 (k + 2) (2 * k + 5)) = none := by
  have h1 : highLevelNext (.C0 (k + 2) (2 * k + 5)) = evalM k 0 (4 + 2 * k) 0 false := by
    simp only [highLevelNext, evalCPos]
    simp
    congr 1
    omega
  have h2 := evalM_bulk 0 k 0 4 0 false
  rw [Nat.zero_add, Nat.zero_add] at h2
  rw [h1, h2]
  simp [evalM, evalS, evalR]

def chainA : ℕ → ℕ → ℕ
  | 0, k => k + 2
  | i + 1, k => chainA i (2 * k + 4)

def chainSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, k => (2 * k + 6) + chainSum i (2 * k + 4)

theorem chainA_ge_two (i : ℕ) : ∀ k, 2 ≤ chainA i k := by
  induction i with
  | zero => intro k; simp [chainA]
  | succ i ih => intro k; exact ih _

theorem c0_chain (i : ℕ) : ∀ k r,
    (Option.bind · highLevelNext)^[i] (some (.C0 (k + 2) (chainSum i k + r))) =
      some (.C0 (chainA i k) r) := by
  induction i with
  | zero => intro k r; simp [chainSum, chainA]
  | succ i ih =>
    intro k r
    rw [Function.iterate_succ_apply]
    have hstep : (some (HighLevelState.C0 (k + 2) (chainSum (i + 1) k + r))).bind highLevelNext =
        some (.C0 ((2 * k + 4) + 2) (chainSum i (2 * k + 4) + r)) := by
      show highLevelNext (.C0 (k + 2) (chainSum (i + 1) k + r)) = _
      rw [show chainSum (i + 1) k + r = 2 * k + 6 + (chainSum i (2 * k + 4) + r) by
        simp [chainSum]; omega, c0_double]
    rw [hstep, ih]
    rfl

theorem c0_zero_shift (b : ℕ) : highLevelNext (.C0 0 (b + 2)) = highLevelNext (.C0 2 b) := by
  simp [highLevelNext]

theorem collatzHalts_of_iter {s s' : HighLevelState} {n : ℕ}
    (h : (Option.bind · highLevelNext)^[n] (some s) = some s')
    (h' : highLevelNext s' = none) : CollatzHalts highLevelNext s := by
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply', h]
  simp [h']

theorem chain_halts (i : ℕ) :
    CollatzHalts highLevelNext (.C0 2 (chainSum i 0 + (2 * chainA i 0 + 1))) := by
  have hc := c0_chain i 0 (2 * chainA i 0 + 1)
  obtain ⟨m, hm⟩ : ∃ m, chainA i 0 = m + 2 := ⟨chainA i 0 - 2, by have := chainA_ge_two i 0; omega⟩
  refine collatzHalts_of_iter hc ?_
  rw [hm, show 2 * (m + 2) + 1 = 2 * m + 5 by omega]
  exact c0_halt_edge m

theorem chainA_closed (i : ℕ) : ∀ k, chainA i k + 2 = 2 ^ i * (k + 4) := by
  induction i with
  | zero => intro k; simp [chainA]
  | succ i ih =>
    intro k
    rw [chainA, ih, pow_succ]
    ring

theorem chainSum_closed (i : ℕ) : ∀ k, chainSum i k + 2 * i + 2 * (k + 4) = (k + 4) * 2 ^ (i + 1) := by
  induction i with
  | zero => intro k; simp [chainSum]; ring
  | succ i ih =>
    intro k
    have h := ih (2 * k + 4)
    rw [chainSum, pow_succ 2 (i + 1)]
    linarith [h]

theorem halts_from_chain_start (i : ℕ) :
    CollatzHalts highLevelNext (.C0 0 (2 ^ (i + 4) - 2 * i - 9)) := by
  have hA := chainA_closed i 0
  have hS := chainSum_closed i 0
  have hp : 2 ^ (i + 4) = 2 ^ (i + 1) * 8 := by
    rw [show i + 4 = (i + 1) + 3 by ring, pow_add]; norm_num
  have hp2 : 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
  have hB : 2 ^ (i + 4) - 2 * i - 9 = (chainSum i 0 + (2 * chainA i 0 + 1)) + 2 := by
    simp only [Nat.zero_add] at hA hS
    omega
  have h := chain_halts i
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [hB]
  rcases n with _ | n
  · simp at hn
  · rw [Function.iterate_succ_apply] at hn ⊢
    show (Option.bind · highLevelNext)^[n] (highLevelNext (.C0 0 (chainSum i 0 + (2 * chainA i 0 + 1) + 2))) |>.isNone
    rw [c0_zero_shift]
    exact hn

theorem c0_end_eq (k : ℕ) : highLevelNext (.C0 (k + 2) (2 * k + 4)) = some (.C0 0 (4 * k + 11)) := by
  have h1 : highLevelNext (.C0 (k + 2) (2 * k + 4)) = evalM k 0 (3 + 2 * k) 0 false := by
    simp only [highLevelNext, evalCPos]; simp; congr 1; omega
  have h2 := evalM_bulk 0 k 0 3 0 false
  rw [Nat.zero_add, Nat.zero_add] at h2
  rw [h1, h2]
  simp [evalM, evalS, evalR]
  omega

theorem c0_end_m1 (k : ℕ) : highLevelNext (.C0 (k + 2) (2 * k + 3)) = some (.C0 0 (4 * k + 13)) := by
  have h1 : highLevelNext (.C0 (k + 2) (2 * k + 3)) = evalM k 0 (2 + 2 * k) 0 false := by
    simp only [highLevelNext, evalCPos]; simp; congr 1; omega
  have h2 := evalM_bulk 0 k 0 2 0 false
  rw [Nat.zero_add, Nat.zero_add] at h2
  rw [h1, h2]
  simp [evalM, evalS, evalR]
  omega

theorem c0_end_m2 (k : ℕ) : highLevelNext (.C0 (k + 2) (2 * k + 2)) = some (.C0 0 (4 * k + 8)) := by
  have h1 : highLevelNext (.C0 (k + 2) (2 * k + 2)) = evalM k 0 (1 + 2 * k) 0 false := by
    simp only [highLevelNext, evalCPos]; simp; congr 1; omega
  have h2 := evalM_bulk 0 k 0 1 0 false
  rw [Nat.zero_add, Nat.zero_add] at h2
  rw [h1, h2]
  simp [evalM, evalS]
  omega

theorem c0_end_m3 (k : ℕ) : highLevelNext (.C0 (k + 2) (2 * k + 1)) = some (.C0 (2 * k + 4) 0) := by
  have h1 : highLevelNext (.C0 (k + 2) (2 * k + 1)) = evalM k 0 (0 + 2 * k) 0 false := by
    simp only [highLevelNext, evalCPos]; simp
  have h2 := evalM_bulk 0 k 0 0 0 false
  rw [Nat.zero_add] at h2
  rw [h1, h2]
  simp [evalM, evalS]

end Holdout116
