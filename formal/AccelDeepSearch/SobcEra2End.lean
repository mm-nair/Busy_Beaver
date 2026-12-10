import AccelDeepSearch.SobcEra2

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

theorem reaches_era2_counter_start :
    (init [] : Cfg (Fin 2) (Fin 6)) [target]⊢*
      (cfg (((default : ListBlank (Fin 2)) <+ era2PrefR) <+ fuelR ^ (2 * 321163084821590067792163))
        [] 3 3) := by
  have h1 := reaches_reset_end
  rw [conv_start_eq] at h1
  rw [show (8 ^ 23 - 1) / 7 + 17 * 8 ^ 25 = 642326169643180135584268 + 61 by norm_num] at h1
  have h2 := conv_through (default : ListBlank (Fin 2)) 642326169643180135584268
  rw [era2_std_eq, show 642326169643180135584268 + 58 = 2 * 321163084821590067792163 by norm_num] at h2
  exact h1.trans h2.to_star

theorem era2_tail (L : ListBlank (Fin 2)) (J : ℕ) :
    (cfg (L <+ fuelR ^ (2 * J)) [] 3 3) [target]⊢*
      (cfg L (List.replicate J 0) 0 (3 + wallGain 0 J + 2 * (4 * 8 ^ J - 1))) := by
  have h2 := run_fuel J L 0 3
  rw [Nat.zero_add] at h2
  have hmax : 3 + 4 * dval (List.replicate J 7) = 4 * 8 ^ J - 1 := by
    have h := dval_rep7 J []
    simp only [List.append_nil, dval] at h
    have hp : 1 ≤ 8 ^ J := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h3 := era_run (4 * 8 ^ J - 1) L (List.replicate J 7) 3 (3 + wallGain 0 J) (valid_rep7 J)
    (by norm_num) hmax
  rw [List.length_replicate] at h3
  exact h2.trans h3

theorem reaches_era2_exhaustion :
    (init [] : Cfg (Fin 2) (Fin 6)) [target]⊢*
      (cfg ((default : ListBlank (Fin 2)) <+ era2PrefR) (List.replicate 321163084821590067792163 0) 0
        (3 + wallGain 0 321163084821590067792163 + 2 * (4 * 8 ^ 321163084821590067792163 - 1))) :=
  reaches_era2_counter_start.trans (era2_tail _ 321163084821590067792163)

end AccelDeepSearch.Sobc
