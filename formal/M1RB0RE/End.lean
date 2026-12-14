import M1RB0RE.Turn

namespace M1RB0RE

open BusyBeaver SixState Turing

theorem end_raw  (l : ListBlank (Fin 2)) :
    (l {{C}}> (([1] : List (Fin 2)) +> default)) [target]⊢⁺
      ((l <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default) := by
  have h0 : (l {{C}}> (([1] : List (Fin 2)) +> default)) [target]⊢⁺ ((l <+ ([1, 0, 1, 1] : List (Fin 2))) {{A}}> default) := by
    try simp only [ListBlank.append_pow_succ]
    bb_steps
  exact h0

end M1RB0RE
