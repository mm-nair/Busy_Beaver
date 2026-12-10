import sys

PRE = open(sys.argv[1]).read()

body = []
body.append('''theorem rot_pow (x y W : List (Fin 2)) (z : ℕ) :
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
''')
for v, name in ((1, "tick_low1"), (2, "tick_low2"), (3, "tick_low3")):
    body.append(f'''theorem tick_low_{v} (l : ListBlank (Fin 2)) (rds : List ℕ) (k : ℕ) :
    (cfg l rds {v} k) [target]⊢⁺ (cfg l rds {v - 1} (k + 2)) := by
  have h := {name} k (l <+ (digitsR rds ++ headR))
  unfold cfg counterR
  rw [← List.append_assoc, split_left, ← List.append_assoc, split_left]
  exact h
''')
X0 = "[1, 1, 1, 1]"
Y0 = "[1, 1, 0, 1, 1, 1, 0, 1]"
X7 = "[0, 1, 1, 1]"
Y7 = "[0, 1, 1, 1, 1, 1, 1, 1]"
for u in range(1, 8):
    body.append(f'''theorem tick_borrow_{u} (l : ListBlank (Fin 2)) (rest : List ℕ) (z k : ℕ) :
    (cfg l (List.replicate z 0 ++ {u} :: rest) 0 k) [target]⊢⁺
      (cfg l (List.replicate z 7 ++ {u - 1} :: rest) 3 (k + 2)) := by
  have h := tick_borrow{u} z k (l <+ ([1, 1, 1] ++ (digitsR rest ++ headR)))
  have e1 : counterR (List.replicate z 0 ++ {u} :: rest) 0 =
      (tailR ++ [0, 1, 1, 1, 0, 1]) ++ (({X0} ++ {Y0}) ^ z ++
        (({X0} ++ (chunkR {u}).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow {X0} {Y0} (chunkR {u} ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ {X0} from rfl, show chunkR 0 = {Y0} ++ {X0} from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  have e2 : counterR (List.replicate z 7 ++ {u - 1} :: rest) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (({X7} ++ {Y7}) ^ z ++
        (({X7} ++ (chunkR {u - 1}).take 9) ++ ([1, 1, 1] ++ (digitsR rest ++ headR)))) := by
    unfold counterR
    rw [digitsR_replicate, digitsR]
    have hr := rot_pow {X7} {Y7} (chunkR {u - 1} ++ digitsR rest ++ headR) z
    simp only [List.append_assoc] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ {X7} from rfl, show chunkR 7 = {Y7} ++ {X7} from rfl]
    simp only [List.append_assoc]
    rw [hr]
    rfl
  unfold cfg
  rw [e1, e2, split4, split4]
  exact h
''')
body.append(f'''theorem event_step (l : ListBlank (Fin 2)) (z k : ℕ) :
    (cfg (l <+ (fuelR ++ fuelR)) (List.replicate z 0) 0 k) [target]⊢⁺
      (cfg l (List.replicate (z + 1) 7) 3 (k + 2)) := by
  have h := event_fuel z k l
  have e1 : ((l <+ (fuelR ++ fuelR)) <+ counterR (List.replicate z 0) 0) =
      (l <+ ((tailR ++ [0, 1, 1, 1, 0, 1]) ++ (({X0} ++ {Y0}) ^ z ++
        ({X0} ++ (headR ++ (fuelR ++ fuelR)))))) := by
    rw [ListBlank.append_append]
    congr 1
    unfold counterR
    rw [show List.replicate z 0 = List.replicate z 0 ++ [] by simp, digitsR_replicate, digitsR]
    have hr := rot_pow {X0} {Y0} (headR ++ (fuelR ++ fuelR)) z
    simp only [List.append_assoc, List.append_nil] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ {X0} from rfl, show chunkR 0 = {Y0} ++ {X0} from rfl]
    simp only [List.append_assoc]
    rw [hr]
  have e2 : counterR (List.replicate (z + 1) 7) 3 =
      (tailR ++ [0, 1, 1, 1, 1, 1]) ++ (({X7} ++ {Y7}) ^ z ++
        (({X7} ++ {Y7}) ++ ({X7} ++ headR))) := by
    unfold counterR
    rw [show List.replicate (z + 1) 7 = List.replicate (z + 1) 7 ++ [] by simp, digitsR_replicate, digitsR]
    have hr := rot_pow {X7} {Y7} headR (z + 1)
    simp only [List.append_assoc, List.append_nil] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ {X7} from rfl, show chunkR 7 = {Y7} ++ {X7} from rfl]
    simp only [List.append_assoc]
    rw [hr, list_pow_succ']
    simp only [List.append_assoc]
  unfold cfg
  rw [e1, e2, split3 l (tailR ++ [0, 1, 1, 1, 0, 1]), split3 l (tailR ++ [0, 1, 1, 1, 1, 1])]
  exact h
''')
sys.stdout.write(PRE + "\n".join(body) + "\nend AccelDeepSearch.Sobc\n")
