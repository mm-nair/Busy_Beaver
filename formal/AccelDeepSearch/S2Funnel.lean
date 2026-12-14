import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA
import AccelDeepSearch.PowTwoCriterion

namespace AccelDeepSearch.S2

open BusyBeaver
open BusyBeaver.M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA Stack

theorem collatzHalts_of_iter {s : State} {n : ℕ} {s' : State}
    (h : (Option.bind · next)^[n] (some s) = some s') (h' : CollatzHalts next s') :
    CollatzHalts next s := by
  obtain ⟨k, hk⟩ := h'
  refine ⟨k + n, ?_⟩
  rw [Function.iterate_add_apply, h]
  exact hk

theorem funnel_step (j : ℕ) (R : List ℕ) :
    (Option.bind · next)^[2] (some (.E (2 * j + 2) [] R)) =
      some (.E j [] ((j + 1) :: R)) := by
  have h1 : next (.E (2 * j + 2) [] R) = some (.D (2 * j) 0 [] (0 :: R)) := rfl
  have hev : (2 * j) % 2 = 0 := by omega
  have hdiv : 2 * j / 2 = j := by omega
  have h2 : next (.D (2 * j) 0 [] (0 :: R)) = some (.E j [] ((j + 1) :: R)) := by
    simp only [next, hev, hdiv, ↓reduceIte, Nat.zero_add]
  rw [Function.iterate_succ_apply, Function.iterate_one]
  show Option.bind (next (.E (2 * j + 2) [] R)) next = _
  rw [h1]
  exact h2

theorem halts_of_pow (k : ℕ) : ∀ (x : ℕ) (R : List ℕ), x + 2 = 2 ^ (k + 1) →
    CollatzHalts next (.E x [] R) := by
  induction k with
  | zero =>
    intro x R h
    have : x = 0 := by simpa using h
    subst this
    exact ⟨1, rfl⟩
  | succ k ih =>
    intro x R h
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have hpos : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, x = 2 * j + 2 := ⟨(x - 2) / 2, by omega⟩
    refine collatzHalts_of_iter (funnel_step j R) (ih j _ ?_)
    omega

theorem halt_state (s : State) (h : next s = none) : ∃ R, s = .E 0 [] R := by
  rcases s with ⟨a, b, L, R⟩ | ⟨a, L, R⟩
  · simp only [next] at h
    split_ifs at h <;> cases R <;> simp at h
  · rcases a with _ | _ | a <;> rcases L with _ | ⟨c, L⟩
    · exact ⟨R, rfl⟩
    all_goals simp [next] at h

theorem isHalt_iff_funnel_pow_two :
    IsHalt target ↔
      ∃ n x R k, (Option.bind · next)^[n] (some start) = some (.E x [] R) ∧
        x + 2 = 2 ^ (k + 1) := by
  rw [isHalt_iff_acceleration]
  constructor
  · intro ⟨N, hN⟩
    have key : ∀ n, (Option.bind · next)^[n] (some start) = none →
        ∃ n x R k, (Option.bind · next)^[n] (some start) = some (.E x [] R) ∧
          x + 2 = 2 ^ (k + 1) := by
      intro n
      induction n with
      | zero => intro h; exact absurd h (by simp)
      | succ n ih =>
        intro h
        rw [Function.iterate_succ_apply'] at h
        cases hgn : (Option.bind · next)^[n] (some start) with
        | none => exact ih hgn
        | some s =>
          rw [hgn] at h
          obtain ⟨R, rfl⟩ := halt_state s h
          exact ⟨n, 0, R, 0, hgn, rfl⟩
    exact key N (Option.isNone_iff_eq_none.mp hN)
  · intro ⟨n, x, R, k, hn, hk⟩
    exact collatzHalts_of_iter hn (halts_of_pow k x R hk)

end AccelDeepSearch.S2
