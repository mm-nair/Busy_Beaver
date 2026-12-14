import AccelDeepSearch.SobcTick
import AccelDeepSearch.SobcEvent

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

def wallR : List (Fin 2) := [1, 1, 1, 0, 1, 0]
def tailR : List (Fin 2) := [1, 1, 1, 1, 1, 1, 1]
def headR : List (Fin 2) := [1, 1, 0, 1, 1, 1]
def fuelR : List (Fin 2) := [0, 1, 1, 1, 1, 1]

def chunkR : ℕ → List (Fin 2)
  | 0 => [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1]
  | 1 => [0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]
  | 2 => [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 3 => [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 4 => [1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1]
  | 5 => [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1]
  | 6 => [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]
  | 7 => [0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
  | _ => []

def lowR : ℕ → List (Fin 2)
  | 0 => [0, 1, 1, 1, 0, 1, 1, 1, 1, 1]
  | 1 => [0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 2 => [0, 1, 1, 1, 0, 1, 0, 1, 1, 1]
  | 3 => [0, 1, 1, 1, 1, 1, 0, 1, 1, 1]
  | _ => []

def digitsR : List ℕ → List (Fin 2)
  | [] => []
  | d :: t => chunkR d ++ digitsR t

def counterR (rds : List ℕ) (low : ℕ) : List (Fin 2) :=
  tailR ++ (lowR low ++ (digitsR rds ++ headR))

def cfg (l : ListBlank (Fin 2)) (rds : List ℕ) (low k : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((l <+ counterR rds low) <+ (wallR ^ k)) {{B}}> default

theorem split_left (l : ListBlank (Fin 2)) (a b : List (Fin 2)) :
    (l <+ (a ++ b)) = ((l <+ b) <+ a) := by
  rw [ListBlank.append_append]

theorem rot_pow (x y W : List (Fin 2)) (z : ℕ) :
    x ++ ((y ++ x) ^ z ++ W) = (x ++ y) ^ z ++ (x ++ W) := by
  induction z generalizing W with
  | zero => simp [list_pow_zero]
  | succ z ih =>
    rw [list_pow_succ, list_pow_succ]
    simp only [List.append_assoc]
    rw [ih]

theorem split4 (l : ListBlank (Fin 2)) (a b c d : List (Fin 2)) :
    (l <+ (a ++ (b ++ (c ++ d)))) = ((((l <+ d) <+ c) <+ b) <+ a) := by
  rw [split_left, split_left, split_left]

theorem split3 (l : ListBlank (Fin 2)) (a b c : List (Fin 2)) :
    (l <+ (a ++ (b ++ c))) = (((l <+ c) <+ b) <+ a) := by
  rw [split_left, split_left]

theorem digitsR_replicate (d z : ℕ) (t : List ℕ) :
    digitsR (List.replicate z d ++ t) = chunkR d ^ z ++ digitsR t := by
  induction z with
  | zero => simp [list_pow_zero]
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append, digitsR, ih, list_pow_succ, List.append_assoc]

theorem tick_low_1 (l : ListBlank (Fin 2)) (rds : List ℕ) (k : ℕ) :
    (cfg l rds 1 k) [target]⊢⁺ (cfg l rds 0 (k + 2)) := by
  have h := tick_low1 k (l <+ (digitsR rds ++ headR))
  unfold cfg counterR
  rw [← List.append_assoc, split_left, ← List.append_assoc, split_left]
  exact h

theorem tick_low_2 (l : ListBlank (Fin 2)) (rds : List ℕ) (k : ℕ) :
    (cfg l rds 2 k) [target]⊢⁺ (cfg l rds 1 (k + 2)) := by
  have h := tick_low2 k (l <+ (digitsR rds ++ headR))
  unfold cfg counterR
  rw [← List.append_assoc, split_left, ← List.append_assoc, split_left]
  exact h

theorem tick_low_3 (l : ListBlank (Fin 2)) (rds : List ℕ) (k : ℕ) :
    (cfg l rds 3 k) [target]⊢⁺ (cfg l rds 2 (k + 2)) := by
  have h := tick_low3 k (l <+ (digitsR rds ++ headR))
  unfold cfg counterR
  rw [← List.append_assoc, split_left, ← List.append_assoc, split_left]
  exact h

theorem tick_borrow_1 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ 1 :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ 0 :: rest) 3 (k + 2)) := by
  have h := tick_borrow1 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ 1 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 1).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 1 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ 0 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 0).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 0 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h

theorem tick_borrow_2 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ 2 :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ 1 :: rest) 3 (k + 2)) := by
  have h := tick_borrow2 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ 2 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 2).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 2 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ 1 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 1).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 1 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h

theorem tick_borrow_3 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ 3 :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ 2 :: rest) 3 (k + 2)) := by
  have h := tick_borrow3 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ 3 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 3).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 3 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ 2 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 2).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 2 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h

theorem tick_borrow_4 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ 4 :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ 3 :: rest) 3 (k + 2)) := by
  have h := tick_borrow4 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ 4 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 4).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 4 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ 3 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 3).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 3 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h

theorem tick_borrow_5 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ 5 :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ 4 :: rest) 3 (k + 2)) := by
  have h := tick_borrow5 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ 5 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 5).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 5 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ 4 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 4).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 4 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h

theorem tick_borrow_6 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ 6 :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ 5 :: rest) 3 (k + 2)) := by
  have h := tick_borrow6 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ 6 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 6).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 6 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ 5 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 5).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 5 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h

theorem tick_borrow_7 (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ 7 :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ 6 :: rest) 3 (k + 2)) := by
  have h := tick_borrow7 z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ 7 :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        (([1, 1, 1, 1] ++ (chunkR 7).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (chunkR 7 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ 6 :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ (chunkR 6).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] (chunkR 6 ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h

theorem event_step (l : ListBlank (Fin 2)) (z k : ℕ) :
    (cfg (l <+ (fuelR ++ fuelR)) (List.replicate z 0) 0 k) [target]⊢⁺
      (cfg l (List.replicate (z + 1) 7) 3 (k + 2)) := by
  have h := event_fuel z k l
  have e1 : ((l <+ (fuelR ++ fuelR)) <+ counterR (List.replicate z 0) 0) =
      (l <+ ((tailR ++ [0, 1, 1, 1, 0, 1]) ++ (([1, 1, 1, 1] ++ [1, 1, 0, 1, 1, 1, 0, 1]) ^ z ++
        ([1, 1, 1, 1] ++ (headR ++ (fuelR ++ fuelR)))))) := by
    rw [ListBlank.append_append]
    congr 1
    unfold counterR
    rw [show List.replicate z 0 = List.replicate z 0 ++ [] by simp, digitsR_replicate, digitsR]
    have hr := rot_pow [1, 1, 1, 1] [1, 1, 0, 1, 1, 1, 0, 1] (headR ++ (fuelR ++ fuelR)) z
    simp only [List.append_assoc, List.append_nil] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl, show chunkR 0 = [1, 1, 0, 1, 1, 1, 0, 1] ++ [1, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr]
  have e2 : counterR (List.replicate (z + 1) 7) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ^ z ++
        (([0, 1, 1, 1] ++ [0, 1, 1, 1, 1, 1, 1, 1]) ++ ([0, 1, 1, 1] ++ headR))) := by
    unfold counterR
    rw [show List.replicate (z + 1) 7 = List.replicate (z + 1) 7 ++ [] by simp, digitsR_replicate, digitsR]
    have hr := rot_pow [0, 1, 1, 1] [0, 1, 1, 1, 1, 1, 1, 1] headR (z + 1)
    simp only [List.append_assoc, List.append_nil] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl, show chunkR 7 = [0, 1, 1, 1, 1, 1, 1, 1] ++ [0, 1, 1, 1] from rfl]
    simp only [List.append_assoc]
    rw [hr, list_pow_succ']
    simp only [List.append_assoc]
  unfold cfg
  rw [e1, e2, split3 l (tailR ++ [0, 1, 1, 1, 0, 1]), split3 l (tailR ++ [0, 1, 1, 1, 1, 1])]
  exact h

end AccelDeepSearch.Sobc
