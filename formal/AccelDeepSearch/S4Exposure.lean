import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF
import AccelDeepSearch.PowTwoCriterion

namespace AccelDeepSearch.S4

open BusyBeaver
open BusyBeaver.M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF Stack

theorem iter_sub2 (q : ℕ) : ∀ (a : ℕ) (L R : List ℕ),
    (Option.bind · next)^[q] (some (.C (a + 2 * q) L R)) =
      some (.C a (bumpHeadBy q L) (bumpHeadBy q R)) := by
  induction q with
  | zero => intro a L R; rfl
  | succ q ih =>
    intro a L R
    rw [Function.iterate_succ_apply]
    have h : a + 2 * (q + 1) = (a + 2 * q) + 2 := by omega
    rw [h]
    show (Option.bind · next)^[q] (next (.C ((a + 2 * q) + 2) L R)) = _
    rw [show next (.C ((a + 2 * q) + 2) L R) =
      some (.C (a + 2 * q) (bumpHead L) (bumpHead R)) from rfl, ih]
    rfl

theorem bumpHeadBy_single (n : ℕ) : ∀ b : ℕ, bumpHeadBy n [b] = [b + n] := by
  induction n with
  | zero => intro b; rfl
  | succ n ihn =>
    intro b
    show bumpHeadBy n [b + 1] = _
    rw [ihn, show b + 1 + n = b + (n + 1) by omega]

theorem bumpHeadBy_nil (q : ℕ) : bumpHeadBy (q + 1) ([] : List ℕ) = [q] := by
  show bumpHeadBy q [0] = [q]
  rw [bumpHeadBy_single]
  simp

theorem halts_zero (R : List ℕ) : CollatzHalts next (.C 0 [] R) := ⟨1, rfl⟩

theorem halts_one (R : List ℕ) : CollatzHalts next (.C 1 [] R) := ⟨2, rfl⟩

theorem odd_step (q : ℕ) (R : List ℕ) :
    (Option.bind · next)^[(q + 1) + 1] (some (.C (2 * (q + 1) + 1) [] R)) =
      some (.C (q + 1) [] (0 :: bumpHeadBy (q + 1) R)) := by
  rw [Function.iterate_succ_apply', show 2 * (q + 1) + 1 = 1 + 2 * (q + 1) by omega,
    iter_sub2 (q + 1) 1 [] R, bumpHeadBy_nil]
  rfl

theorem collatzHalts_of_iter {s : State} {n : ℕ} {s' : State}
    (h : (Option.bind · next)^[n] (some s) = some s') (h' : CollatzHalts next s') :
    CollatzHalts next s := by
  obtain ⟨k, hk⟩ := h'
  refine ⟨k + n, ?_⟩
  rw [Function.iterate_add_apply, h]
  exact hk

theorem halts_of_pow (m : ℕ) : ∀ (a : ℕ) (R : List ℕ), a + 1 = 2 ^ m →
    CollatzHalts next (.C a [] R) := by
  induction m with
  | zero =>
    intro a R h
    have : a = 0 := by simpa using h
    subst this
    exact halts_zero R
  | succ m ih =>
    intro a R h
    rcases m with _ | m
    · have : a = 1 := by simpa using h
      subst this
      exact halts_one R
    · have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      have hpos : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      obtain ⟨q, hq⟩ : ∃ q, a = 2 * (q + 1) + 1 := ⟨(a - 3) / 2, by omega⟩
      subst hq
      refine collatzHalts_of_iter (odd_step q R) (ih (q + 1) _ ?_)
      omega

theorem halt_state (s : State) (h : next s = none) : ∃ R, s = .C 0 [] R := by
  obtain ⟨a, L, R⟩ := s
  rcases a with _ | _ | a <;> rcases L with _ | ⟨b, L⟩
  · exact ⟨R, rfl⟩
  all_goals simp [next] at h

theorem isHalt_iff_exposure_pow_two :
    IsHalt target ↔
      ∃ n a R m, (Option.bind · next)^[n] (some start) = some (.C a [] R) ∧ a + 1 = 2 ^ m := by
  rw [isHalt_iff_acceleration]
  constructor
  · intro ⟨N, hN⟩
    have key : ∀ n, (Option.bind · next)^[n] (some start) = none →
        ∃ n a R m, (Option.bind · next)^[n] (some start) = some (.C a [] R) ∧ a + 1 = 2 ^ m := by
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
  · intro ⟨n, a, R, m, hn, hm⟩
    exact collatzHalts_of_iter hn (halts_of_pow m a R hm)

end AccelDeepSearch.S4
