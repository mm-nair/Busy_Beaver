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

def stackL : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], L => L
  | m :: ms, L => ((stackL ms L) <+ ([1, 1, 0] : List (Fin 2))) <+ (([1, 0] : List (Fin 2)) ^ (m + 2))

def lout : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], R => R
  | m :: ms, R => lout ms (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ m) +> R))

theorem leftPass (ms : List ℕ) (L R : ListBlank (Fin 2)) :
    ((stackL ms L) <{{B}} R) [target]⊢* (L <{{B}} (lout ms R)) := by
  induction ms generalizing R with
  | nil => bb_refl
  | cons m ms ih =>
    have h1 := chainL_B_01 (m + 2) ((stackL ms L) <+ ([1, 1, 0] : List (Fin 2))) R
    have h2 := stackL_step m (stackL ms L) R
    have h3 := ih (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ m) +> R))
    exact (h1.trans (h2.to_star.trans h3))

def rchunks : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], R => R
  | n :: ns, R => ([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ n) +> rchunks ns R)

theorem rchunks_append (a b : List ℕ) (R : ListBlank (Fin 2)) :
    rchunks (a ++ b) R = rchunks a (rchunks b R) := by
  induction a with
  | nil => rfl
  | cons n a ih => simp only [List.cons_append, rchunks, ih]

theorem lout_eq (ms : List ℕ) (R : ListBlank (Fin 2)) : lout ms R = rchunks ms.reverse R := by
  induction ms generalizing R with
  | nil => rfl
  | cons m ms ih =>
    simp only [lout, ih, List.reverse_cons, rchunks_append, rchunks]

end M1RB0RE
