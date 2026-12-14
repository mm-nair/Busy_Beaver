import AccelDeepSearch.SobcFront
import AccelDeepSearch.SobcMain

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

theorem cycle_of (A B : List (Fin 2)) (l : ListBlank (Fin 2))
    (H : ∀ z k : ℕ, (cfgN (l <+ A) (List.replicate z 0) 0 k) [target]⊢⁺
      (cfgN (l <+ B) (List.replicate z 7) 3 (k + 2))) (n k : ℕ) :
    (cfgN (l <+ A) (List.replicate n 0) 0 k) [target]⊢*
      (cfgN (l <+ B) (List.replicate n 0) 0 (k + 8 ^ (n + 1))) := by
  have h1 := H n k
  have hmax : 3 + 4 * dval (List.replicate n 7) = 4 * 8 ^ n - 1 := by
    have h := dval_rep7 n []
    simp only [List.append_nil, dval] at h
    have hp : 1 ≤ 8 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h2 := eraN_run (4 * 8 ^ n - 1) (l <+ B) (List.replicate n 7) 3 (k + 2) (valid_rep7 n)
    (by norm_num) hmax
  rw [List.length_replicate] at h2
  have hk : k + 2 + 2 * (4 * 8 ^ n - 1) = k + 8 ^ (n + 1) := by
    have hp : 1 ≤ 8 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  rw [hk] at h2
  exact h1.to_star.trans h2

theorem reset_run (l : ListBlank (Fin 2)) (n k : ℕ) :
    (cfgN (l <+ frontR0) (List.replicate n 0) 0 k) [target]⊢*
      (cfgN (l <+ frontR17) (List.replicate n 0) 0 (k + 17 * 8 ^ (n + 1))) := by
  have c0 := cycle_of frontR0 frontR1 l (front_step0 l) n k
  rw [show k + 8 ^ (n + 1) = k + 1 * 8 ^ (n + 1) by ring] at c0
  have c1 := cycle_of frontR1 frontR2 l (front_step1 l) n (k + 1 * 8 ^ (n + 1))
  rw [show k + 1 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 2 * 8 ^ (n + 1) by ring] at c1
  have c2 := cycle_of frontR2 frontR3 l (front_step2 l) n (k + 2 * 8 ^ (n + 1))
  rw [show k + 2 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 3 * 8 ^ (n + 1) by ring] at c2
  have c3 := cycle_of frontR3 frontR4 l (front_step3 l) n (k + 3 * 8 ^ (n + 1))
  rw [show k + 3 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 4 * 8 ^ (n + 1) by ring] at c3
  have c4 := cycle_of frontR4 frontR5 l (front_step4 l) n (k + 4 * 8 ^ (n + 1))
  rw [show k + 4 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 5 * 8 ^ (n + 1) by ring] at c4
  have c5 := cycle_of frontR5 frontR6 l (front_step5 l) n (k + 5 * 8 ^ (n + 1))
  rw [show k + 5 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 6 * 8 ^ (n + 1) by ring] at c5
  have c6 := cycle_of frontR6 frontR7 l (front_step6 l) n (k + 6 * 8 ^ (n + 1))
  rw [show k + 6 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 7 * 8 ^ (n + 1) by ring] at c6
  have c7 := cycle_of frontR7 frontR8 l (front_step7 l) n (k + 7 * 8 ^ (n + 1))
  rw [show k + 7 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 8 * 8 ^ (n + 1) by ring] at c7
  have c8 := cycle_of frontR8 frontR9 l (front_step8 l) n (k + 8 * 8 ^ (n + 1))
  rw [show k + 8 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 9 * 8 ^ (n + 1) by ring] at c8
  have c9 := cycle_of frontR9 frontR10 l (front_step9 l) n (k + 9 * 8 ^ (n + 1))
  rw [show k + 9 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 10 * 8 ^ (n + 1) by ring] at c9
  have c10 := cycle_of frontR10 frontR11 l (front_step10 l) n (k + 10 * 8 ^ (n + 1))
  rw [show k + 10 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 11 * 8 ^ (n + 1) by ring] at c10
  have c11 := cycle_of frontR11 frontR12 l (front_step11 l) n (k + 11 * 8 ^ (n + 1))
  rw [show k + 11 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 12 * 8 ^ (n + 1) by ring] at c11
  have c12 := cycle_of frontR12 frontR13 l (front_step12 l) n (k + 12 * 8 ^ (n + 1))
  rw [show k + 12 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 13 * 8 ^ (n + 1) by ring] at c12
  have c13 := cycle_of frontR13 frontR14 l (front_step13 l) n (k + 13 * 8 ^ (n + 1))
  rw [show k + 13 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 14 * 8 ^ (n + 1) by ring] at c13
  have c14 := cycle_of frontR14 frontR15 l (front_step14 l) n (k + 14 * 8 ^ (n + 1))
  rw [show k + 14 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 15 * 8 ^ (n + 1) by ring] at c14
  have c15 := cycle_of frontR15 frontR16 l (front_step15 l) n (k + 15 * 8 ^ (n + 1))
  rw [show k + 15 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 16 * 8 ^ (n + 1) by ring] at c15
  have c16 := cycle_of frontR16 frontR17 l (front_step16 l) n (k + 16 * 8 ^ (n + 1))
  rw [show k + 16 * 8 ^ (n + 1) + 8 ^ (n + 1) = k + 17 * 8 ^ (n + 1) by ring] at c16
  exact ((((((((((((((((c0.trans c1).trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans c13).trans c14).trans c15).trans c16)

theorem default_zeros (n : ℕ) : ((default : ListBlank (Fin 2)) <+ List.replicate n (0 : Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append_cons, ih]
    exact ListBlank.cons_zero_default

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem exhaustion_list :
    counterN (List.replicate 24 0) 0 ++ frontR0 =
      (counterN (List.replicate 21 0) 0 ++ (headR ++ prefixR)) ++ List.replicate 16 (0 : Fin 2) := by
  decide

theorem exhaustion_eq_front (K : ℕ) :
    cfg ((default : ListBlank (Fin 2)) <+ prefixR) (List.replicate 21 0) 0 K =
      cfgN ((default : ListBlank (Fin 2)) <+ frontR0) (List.replicate 24 0) 0 K := by
  rw [cfg_eq_cfgN]
  unfold cfgN
  have key : ((((default : ListBlank (Fin 2)) <+ prefixR) <+ headR) <+ counterN (List.replicate 21 0) 0) =
      (((default : ListBlank (Fin 2)) <+ frontR0) <+ counterN (List.replicate 24 0) 0) := by
    rw [ListBlank.append_append, ListBlank.append_append, ListBlank.append_append, exhaustion_list]
    conv_rhs => rw [← ListBlank.append_append, default_zeros]
    simp only [List.append_assoc]
  rw [key]

theorem reaches_reset_end :
    (init [] : Cfg (Fin 2) (Fin 6)) [target]⊢*
      (cfgN ((default : ListBlank (Fin 2)) <+ frontR17) (List.replicate 24 0) 0
        ((8 ^ 23 - 1) / 7 + 17 * 8 ^ 25)) := by
  have h1 := reaches_fuel_exhaustion
  rw [exhaustion_eq_front] at h1
  exact h1.trans (reset_run _ 24 _)

end AccelDeepSearch.Sobc
