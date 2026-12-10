import AccelDeepSearch.SobcPhase1
import AccelDeepSearch.SobcInit

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

def prefixR : List (Fin 2) := [0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]

set_option maxRecDepth 200000 in
theorem tick_start_eq :
    (cfg (((default : ListBlank (Fin 2)) <+ prefixR) <+ fuelR ^ (2 * 20)) (List.replicate 1 7) 3 11) =
      (((default : ListBlank (Fin 2)) <+ ([1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] : List (Fin 2))) {{B}}> (default : ListBlank (Fin 2))) := by
  unfold cfg
  rw [ListBlank.append_append, ListBlank.append_append, ListBlank.append_append]
  congr 2

set_option maxRecDepth 200000 in
theorem reaches_tick_start :
    (init [] : Cfg (Fin 2) (Fin 6)) [target]⊢*
      (cfg (((default : ListBlank (Fin 2)) <+ prefixR) <+ fuelR ^ (2 * 20)) (List.replicate 1 7) 3 11) := by
  rw [tick_start_eq]
  exact init_reaches_tick_start.to_star

theorem wallGain_value : 11 + wallGain 1 20 + 2 * (4 * 8 ^ 21 - 1) = (8 ^ 23 - 1) / 7 := by
  simp only [wallGain]
  norm_num

theorem reaches_fuel_exhaustion :
    (init [] : Cfg (Fin 2) (Fin 6)) [target]⊢*
      (cfg ((default : ListBlank (Fin 2)) <+ prefixR) (List.replicate 21 0) 0 ((8 ^ 23 - 1) / 7)) := by
  have h1 := reaches_tick_start
  have h2 := run_fuel 20 ((default : ListBlank (Fin 2)) <+ prefixR) 1 11
  have hmax : 3 + 4 * dval (List.replicate 21 7) = 4 * 8 ^ 21 - 1 := by
    have h := dval_rep7 21 []
    simp only [List.append_nil, dval] at h
    omega
  have h3 := era_run (4 * 8 ^ 21 - 1) ((default : ListBlank (Fin 2)) <+ prefixR) (List.replicate 21 7) 3
    (11 + wallGain 1 20) (valid_rep7 21) (by norm_num) hmax
  rw [List.length_replicate, wallGain_value] at h3
  exact (h1.trans h2).trans h3

end AccelDeepSearch.Sobc
