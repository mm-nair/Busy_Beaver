import M1RB0RE.Turn2

namespace M1RB0RE

open BusyBeaver SixState Turing

inductive Carry where
  | cg
  | cd
  | cb
  | ca
  deriving DecidableEq

def Carry.st : Carry → Fin 6
  | .cg => C
  | .cd => D
  | .cb => B
  | .ca => A

def Carry.ctx : Carry → List (Fin 2)
  | .cg => []
  | .cd => [1, 0, 1, 0]
  | .cb => [0, 1, 1, 0]
  | .ca => [1, 1, 0]

def nextC : Carry → ℕ → Carry
  | .ca, _ => .cg
  | _, n => if n = 3 then .cd else if n = 4 then .cb else .cg

def routL : Carry → ℕ → List (Fin 2)
  | .cg, 3 => [1, 0, 1, 0, 1, 0, 1, 1, 1]
  | .cg, 4 => [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1]
  | .cg, n => (([1, 1] : List (Fin 2)) ^ (n - 5)) ++ [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1]
  | .cd, 3 => [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]
  | .cd, 4 => [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]
  | .cd, n => (([1, 1] : List (Fin 2)) ^ (n - 5)) ++ [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]
  | .cb, 3 => [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0]
  | .cb, 4 => [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0]
  | .cb, n => (([1, 1] : List (Fin 2)) ^ (n - 5)) ++ [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0]
  | .ca, 3 => [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
  | .ca, 4 => [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
  | .ca, n => (([1, 1] : List (Fin 2)) ^ (n - 3)) ++ [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

theorem rstep (c : Carry) (n : ℕ) (hn : 3 ≤ n) (L T : ListBlank (Fin 2)) :
    ((L <+ c.ctx) {{c.st}}> (([1, 0, 1, 0, 1, 0, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ n) +> T)))
      [target]⊢⁺ (((L <+ routL c n) <+ (nextC c n).ctx) {{(nextC c n).st}}> T) := by
  rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | h5
  rotate_left 2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rotate_left 1
  · cases c
    · have h := rstep_raw_cg_3 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
    · have h := rstep_raw_cd_3 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
    · have h := rstep_raw_cb_3 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
    · have h := rstep_raw_ca_3 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
  · cases c
    · have h := rstep_raw_cg_4 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
    · have h := rstep_raw_cd_4 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
    · have h := rstep_raw_cb_4 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
    · have h := rstep_raw_ca_4 L T
      simpa [Carry.ctx, Carry.st, nextC, routL, ListBlank.append_append, list_pow_succ] using h
  · have e3 : k + 5 ≠ 3 := by omega
    have e4 : k + 5 ≠ 4 := by omega
    cases c
    · have h := rstep_raw_cg_g k L T
      simpa [Carry.ctx, Carry.st, nextC, routL, e3, e4, ListBlank.append_append, ListBlank.append_assoc] using h
    · have h := rstep_raw_cd_g k L T
      simpa [Carry.ctx, Carry.st, nextC, routL, e3, e4, ListBlank.append_append, ListBlank.append_assoc] using h
    · have h := rstep_raw_cb_g k L T
      simpa [Carry.ctx, Carry.st, nextC, routL, e3, e4, ListBlank.append_append, ListBlank.append_assoc] using h
    · have h := rstep_raw_ca_g k L T
      have e5 : k + 5 - 3 = k + 2 := by omega
      simpa [Carry.ctx, Carry.st, nextC, routL, e3, e4, e5, ListBlank.append_append, ListBlank.append_assoc] using h

def finalC : Carry → List ℕ → Carry
  | c, [] => c
  | c, n :: ns => finalC (nextC c n) ns

def routAll : Carry → List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | _, [], L => L
  | c, n :: ns, L => routAll (nextC c n) ns (L <+ routL c n)

theorem rightPass (ns : List ℕ) (c : Carry) (hns : ∀ n ∈ ns, 3 ≤ n) (L T : ListBlank (Fin 2)) :
    ((L <+ c.ctx) {{c.st}}> (rchunks ns T)) [target]⊢*
      (((routAll c ns L) <+ (finalC c ns).ctx) {{(finalC c ns).st}}> T) := by
  induction ns generalizing c L with
  | nil => bb_refl
  | cons n ns ih =>
    have h1 := rstep c n (hns n (by simp)) L (rchunks ns T)
    have h2 := ih (nextC c n) (fun m hm => hns m (by simp [hm])) (L <+ routL c n)
    exact h1.to_star.trans h2

end M1RB0RE
