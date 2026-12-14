import M1RB0RE.Sweep

namespace M1RB0RE

open BusyBeaver SixState Turing

def hub (x y : ℕ) (l : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ((((l <+ ([0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ y)) <+ (([1, 0] : List (Fin 2)) ^ x)) {{A}}> default)

theorem ones_add_three (y : ℕ) :
    (([1] : List (Fin 2)) ^ (y + 3)) = ([1, 1, 1] : List (Fin 2)) ++ (([1] : List (Fin 2)) ^ y) := by
  simp [list_pow_succ]

theorem pairs_add_five (x : ℕ) :
    (([1, 0] : List (Fin 2)) ^ (x + 5)) =
      ([1, 0, 1, 0, 1, 0, 1, 0] : List (Fin 2)) ++ ((([1, 0] : List (Fin 2)) ^ x) ++ ([1, 0] : List (Fin 2))) := by
  rw [show x + 5 = (x + 1) + 4 by omega, list_pow_succ, list_pow_succ, list_pow_succ, list_pow_succ,
    list_pow_succ']
  simp

theorem sweep (x y : ℕ) (l : ListBlank (Fin 2)) : (hub x (y + 3) l) [target]⊢⁺ (hub (x + 5) y l) := by
  have h := sweep_raw x y l
  unfold hub
  rw [ones_add_three, pairs_add_five, ← ListBlank.append_append, ← ListBlank.append_append,
    ← ListBlank.append_append]
  simpa only [ListBlank.append_append] using h

end M1RB0RE
