import AccelDeepSearch.SobcPhase1

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

def headN : List (Fin 2) := []

def counterN (rds : List ℕ) (low : ℕ) : List (Fin 2) :=
  tailR ++ (lowR low ++ (digitsR rds ++ headN))

def cfgN (l : ListBlank (Fin 2)) (rds : List ℕ) (low k : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((l <+ counterN rds low) <+ (wallR ^ k)) {{B}}> default

theorem cfg_eq_cfgN (l : ListBlank (Fin 2)) (rds : List ℕ) (low k : ℕ) :
    cfg l rds low k = cfgN (l <+ headR) rds low k := by
  unfold cfg cfgN counterR counterN headN
  simp only [List.append_nil, ListBlank.append_append, List.append_assoc]

theorem tickN_low_1 (l : ListBlank (Fin 2)) (rds : List ℕ) (k : ℕ) :
    (cfgN l rds 1 k) [target]⊢⁺ (cfgN l rds 0 (k + 2)) := by
  have h := tick_low1 k (l <+ (digitsR rds ++ headN))
  unfold cfgN counterN
  rw [← List.append_assoc, split_left, ← List.append_assoc, split_left]
  exact h

theorem tickN_low_2 (l : ListBlank (Fin 2)) (rds : List ℕ) (k : ℕ) :
    (cfgN l rds 2 k) [target]⊢⁺ (cfgN l rds 1 (k + 2)) := by
  have h := tick_low2 k (l <+ (digitsR rds ++ headN))
  unfold cfgN counterN
  rw [← List.append_assoc, split_left, ← List.append_assoc, split_left]
  exact h

theorem tickN_low_3 (l : ListBlank (Fin 2)) (rds : List ℕ) (k : ℕ) :
    (cfgN l rds 3 k) [target]⊢⁺ (cfgN l rds 2 (k + 2)) := by
  have h := tick_low3 k (l <+ (digitsR rds ++ headN))
  unfold cfgN counterN
  rw [← List.append_assoc, split_left, ← List.append_assoc, split_left]
  exact h

theorem tickN_borrow_1 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfgN l (List.replicate z 0 ++ 1 :: rest) 0 k) [target]⊢⁺
      (cfgN l (List.replicate z 7 ++ 0 :: rest) 3 (k + 2)) := by
  have h := tick_borrow1 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headN)))
  have e1 : counterN (List.replicate z 0 ++ 1 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 1).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 1 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterN (List.replicate z 7 ++ 0 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 0).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 0 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfgN
  rw [e1, e2, split4, split4]
  exact h

theorem tickN_borrow_2 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfgN l (List.replicate z 0 ++ 2 :: rest) 0 k) [target]⊢⁺
      (cfgN l (List.replicate z 7 ++ 1 :: rest) 3 (k + 2)) := by
  have h := tick_borrow2 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headN)))
  have e1 : counterN (List.replicate z 0 ++ 2 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 2).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 2 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterN (List.replicate z 7 ++ 1 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 1).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 1 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfgN
  rw [e1, e2, split4, split4]
  exact h

theorem tickN_borrow_3 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfgN l (List.replicate z 0 ++ 3 :: rest) 0 k) [target]⊢⁺
      (cfgN l (List.replicate z 7 ++ 2 :: rest) 3 (k + 2)) := by
  have h := tick_borrow3 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headN)))
  have e1 : counterN (List.replicate z 0 ++ 3 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 3).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 3 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterN (List.replicate z 7 ++ 2 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 2).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 2 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfgN
  rw [e1, e2, split4, split4]
  exact h

theorem tickN_borrow_4 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfgN l (List.replicate z 0 ++ 4 :: rest) 0 k) [target]⊢⁺
      (cfgN l (List.replicate z 7 ++ 3 :: rest) 3 (k + 2)) := by
  have h := tick_borrow4 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headN)))
  have e1 : counterN (List.replicate z 0 ++ 4 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 4).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 4 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterN (List.replicate z 7 ++ 3 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 3).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 3 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfgN
  rw [e1, e2, split4, split4]
  exact h

theorem tickN_borrow_5 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfgN l (List.replicate z 0 ++ 5 :: rest) 0 k) [target]⊢⁺
      (cfgN l (List.replicate z 7 ++ 4 :: rest) 3 (k + 2)) := by
  have h := tick_borrow5 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headN)))
  have e1 : counterN (List.replicate z 0 ++ 5 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 5).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 5 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterN (List.replicate z 7 ++ 4 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 4).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 4 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfgN
  rw [e1, e2, split4, split4]
  exact h

theorem tickN_borrow_6 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfgN l (List.replicate z 0 ++ 6 :: rest) 0 k) [target]⊢⁺
      (cfgN l (List.replicate z 7 ++ 5 :: rest) 3 (k + 2)) := by
  have h := tick_borrow6 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headN)))
  have e1 : counterN (List.replicate z 0 ++ 6 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 6).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 6 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterN (List.replicate z 7 ++ 5 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 5).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 5 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfgN
  rw [e1, e2, split4, split4]
  exact h

theorem tickN_borrow_7 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfgN l (List.replicate z 0 ++ 7 :: rest) 0 k) [target]⊢⁺
      (cfgN l (List.replicate z 7 ++ 6 :: rest) 3 (k + 2)) := by
  have h := tick_borrow7 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headN)))
  have e1 : counterN (List.replicate z 0 ++ 7 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 7).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 7 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterN (List.replicate z 7 ++ 6 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 6).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headN)))) := by
    unfold counterN
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 6 ++ digitsR rest ++ headN) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfgN
  rw [e1, e2, split4, split4]
  exact h


theorem tickN_general (l : ListBlank (Fin 2)) (rds : List ℕ) (low k : ℕ) (hv : Valid rds)
    (hl : low < 4) (hne : low + 4 * dval rds ≠ 0) :
    ∃ rds' low', Valid rds' ∧ low' < 4 ∧ rds'.length = rds.length ∧
      low' + 4 * dval rds' + 1 = low + 4 * dval rds ∧
      (cfgN l rds low k) [target]⊢⁺ (cfgN l rds' low' (k + 2)) := by
  match low, hl with
  | 1, _ => exact ⟨rds, 0, hv, by omega, rfl, by omega, tickN_low_1 l rds k⟩
  | 2, _ => exact ⟨rds, 1, hv, by omega, rfl, by omega, tickN_low_2 l rds k⟩
  | 3, _ => exact ⟨rds, 2, hv, by omega, rfl, by omega, tickN_low_3 l rds k⟩
  | 0, _ =>
    have hd : dval rds ≠ 0 := by omega
    obtain ⟨z, u, rest, he, hu, hr⟩ := decomp rds hv hd
    subst he
    have hval : 3 + 4 * dval (List.replicate z 7 ++ u :: rest) + 1 =
        0 + 4 * dval (List.replicate z 0 ++ (u + 1) :: rest) := by
      have h7 := dval_rep7 z (u :: rest)
      rw [dval_rep0]
      simp only [dval] at h7 ⊢
      have : 3 + 4 * dval (List.replicate z 7 ++ u :: rest) + 1 =
          4 * (dval (List.replicate z 7 ++ u :: rest) + 1) := by ring
      rw [this, h7]
      ring
    have hvalid : Valid (List.replicate z 7 ++ u :: rest) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; omega
      · rcases List.mem_cons.mp hx with hx | hx
        · omega
        · exact hr x hx
    have hlen : (List.replicate z 7 ++ u :: rest).length = (List.replicate z 0 ++ (u + 1) :: rest).length := by
      simp
    refine ⟨List.replicate z 7 ++ u :: rest, 3, hvalid, by omega, hlen, hval, ?_⟩
    match u, hu with
    | 0, _ => exact tickN_borrow_1 l rest z k
    | 1, _ => exact tickN_borrow_2 l rest z k
    | 2, _ => exact tickN_borrow_3 l rest z k
    | 3, _ => exact tickN_borrow_4 l rest z k
    | 4, _ => exact tickN_borrow_5 l rest z k
    | 5, _ => exact tickN_borrow_6 l rest z k
    | 6, _ => exact tickN_borrow_7 l rest z k

theorem eraN_run (V : ℕ) : ∀ (l : ListBlank (Fin 2)) (rds : List ℕ) (low k : ℕ), Valid rds → low < 4 →
    low + 4 * dval rds = V →
    (cfgN l rds low k) [target]⊢* (cfgN l (List.replicate rds.length 0) 0 (k + 2 * V)) := by
  induction V with
  | zero =>
    intro l rds low k _ _ hV
    have hlow : low = 0 := by omega
    have hd : dval rds = 0 := by omega
    rw [hlow, ← eq_rep_zero_of_dval rds hd]
    exact ReachesStar.refl _ _
  | succ V ih =>
    intro l rds low k hv hl hV
    obtain ⟨rds', low', hv', hl', hlen, hval, hstep⟩ := tickN_general l rds low k hv hl (by omega)
    have h2 := ih l rds' low' (k + 2) hv' hl' (by omega)
    rw [hlen, show k + 2 + 2 * V = k + 2 * (V + 1) by ring] at h2
    exact hstep.to_star.trans h2

end AccelDeepSearch.Sobc
