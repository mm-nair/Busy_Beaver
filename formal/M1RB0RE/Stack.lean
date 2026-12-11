import M1RB0RE.Y2A

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem stackL_step (m : ℕ) (L R : ListBlank (Fin 2)) :
    ((L <+ ([1, 1, 0] : List (Fin 2))) <{{B}} ((([1, 0] : List (Fin 2)) ^ (m + 2)) +> R)) [target]⊢⁺
      (L <{{B}} (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ m) +> R))) := by
  simp only [ListBlank.append_pow_succ]
  bb_steps

theorem stackR_step (m : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{C}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ (m + 5)) +> R))) [target]⊢⁺
      ((L <+ ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2))) {{C}}> ((([1, 0] : List (Fin 2)) ^ m) +> R)) := by
  simp only [ListBlank.append_pow_succ]
  bb_steps

end M1RB0RE
