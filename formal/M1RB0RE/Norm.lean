import M1RB0RE.Reset0

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem push_gen (w : List (Fin 2)) (n : ℕ) (t : List (Fin 2)) :
    w ++ ((w ^ n) ++ t) = (w ^ n) ++ (w ++ t) := by
  rw [← List.append_assoc, ← list_pow_succ, list_pow_succ', List.append_assoc]

theorem push_one (n : ℕ) (t : List (Fin 2)) :
    (1 : Fin 2) :: ((([1] : List (Fin 2)) ^ n) ++ t) = (([1] : List (Fin 2)) ^ n) ++ ((1 : Fin 2) :: t) :=
  push_gen [1] n t

theorem push_one_one (n : ℕ) (t : List (Fin 2)) :
    (1 : Fin 2) :: ((([1, 1] : List (Fin 2)) ^ n) ++ t) = (([1, 1] : List (Fin 2)) ^ n) ++ ((1 : Fin 2) :: t) := by
  rw [ones_pair_pow]
  exact push_gen [1] (2 * n) t

theorem push_ab (a b : Fin 2) (n : ℕ) (t : List (Fin 2)) :
    a :: b :: ((([a, b] : List (Fin 2)) ^ n) ++ t) = (([a, b] : List (Fin 2)) ^ n) ++ (a :: b :: t) :=
  push_gen [a, b] n t

theorem push_phase (a b : Fin 2) (n : ℕ) (t : List (Fin 2)) :
    a :: ((([b, a] : List (Fin 2)) ^ n) ++ t) = (([a, b] : List (Fin 2)) ^ n) ++ (a :: t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [list_pow_succ, List.cons_append, List.append_assoc, List.nil_append]
    rw [ih]

theorem ones_two_mul (x : ℕ) : (([1] : List (Fin 2)) ^ (2 * x)) = (([1, 1] : List (Fin 2)) ^ x) :=
  (ones_pair_pow x).symm

theorem hub_eq (x y : ℕ) (l : ListBlank (Fin 2)) :
    hub x y l = (l <+ ((([1, 0] : List (Fin 2)) ^ x) ++ ((([1] : List (Fin 2)) ^ y) ++ [0]))) {{A}}> default := by
  unfold hub
  simp only [ListBlank.append_append, List.append_assoc]

macro "tape_norm" : tactic => `(tactic| (
  simp only [hub_eq, ListBlank.append_append, list_pow_succ, ones_two_mul, List.append_assoc,
    List.cons_append, List.nil_append, List.singleton_append, list_pow_zero, List.append_nil]
  try simp only [push_one, push_one_one, push_ab, push_phase, List.append_assoc, List.cons_append,
    List.nil_append]))

end M1RB0RE
