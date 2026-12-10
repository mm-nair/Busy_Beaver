import re
import sys

F = "/mnt/harddrive/Projects/Scraps/bb-accel-deep-search/formal/AccelDeepSearch/"


def stmt(path, name):
    s = open(path).read()
    i = s.index("theorem " + name)
    j = s.index(":= by", i)
    a, b = s[i:j].split("[target]⊢⁺")
    return a, b


def lists(t):
    return re.findall(r"\(\[([0-9, ]*)\] : List \(Fin 2\)\)", t)


a1, b1 = stmt(F + "SobcConv.lean", "conv_part1_raw")
a2, b2 = stmt(F + "SobcConv2.lean", "conv_part2_raw")
la1, lb1, la2, lb2 = lists(a1), lists(b1), lists(a2), lists(b2)
convLeftR = la1[0]
convMidR = lb1[0]
mid = [x.strip() for x in convMidR.split(",")]
win = [x.strip() for x in la2[0].split(",")]
assert mid[:len(win)] == win, "window is not the near end of the middle literal"
restR = ", ".join(mid[len(win):])
convWinR = la2[0]
era2WinR = lb2[0]
era2PrefR = era2WinR + ", " + restR
XR = lb2[-1]
assert lb2[1] == "1" and lb2[2] == "1, 0, 1, 1, 1, 1", lb2[1:3]

out = f'''import AccelDeepSearch.SobcConv2

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

def convLeftR : List (Fin 2) := [{convLeftR}]
def convMidR : List (Fin 2) := [{convMidR}]
def era2PrefR : List (Fin 2) := [{era2PrefR}]
def convRestR : List (Fin 2) := [{restR}]
def convWinR : List (Fin 2) := [{convWinR}]
def era2WinR : List (Fin 2) := [{era2WinR}]
def era2CounterR : List (Fin 2) := [{XR}]

set_option maxRecDepth 200000 in
theorem conv_left_list : counterN (List.replicate 24 0) 0 ++ frontR17 = convLeftR := by
  decide

theorem conv_start_eq (l : ListBlank (Fin 2)) (K : ℕ) :
    cfgN (l <+ frontR17) (List.replicate 24 0) 0 K =
      (((l <+ convLeftR) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ K)) {{{{B}}}}> default) := by
  have key : ((l <+ frontR17) <+ counterN (List.replicate 24 0) 0) = (l <+ convLeftR) := by
    rw [ListBlank.append_append, conv_left_list]
  unfold cfgN
  rw [key]
  rfl

theorem wall_rot (n : ℕ) (R : ListBlank (Fin 2)) :
    ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (n + 1)) +> R) =
      (([1] : List (Fin 2)) +> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ n) +>
        (([1, 1, 0, 1, 0] : List (Fin 2)) +> R))) := by
  rw [ListBlank.append_append, ListBlank.append_append]
  congr 1
  have h := rot_pow ([1] : List (Fin 2)) [1, 1, 0, 1, 0] [1, 1, 0, 1, 0] n
  rw [list_pow_succ', List.append_assoc]
  exact h.symm

theorem wall_rot2 (n : ℕ) :
    ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (n + 1)) +> (([1, 1] : List (Fin 2)) +> default)) =
      (([1] : List (Fin 2)) +> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ n) +>
        (([1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default))) := by
  rw [wall_rot]
  congr 2

theorem conv_part1 (k : ℕ) (l : ListBlank (Fin 2)) :
    (((l <+ convLeftR) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k)) {{{{B}}}}> default) [target]⊢⁺
      ((l <+ convMidR) {{{{C}}}}> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> default))) :=
  conv_part1_raw k l

theorem conv_part2 (k : ℕ) (l : ListBlank (Fin 2)) :
    ((l <+ convWinR) {{{{C}}}}> (([1] : List (Fin 2)) +> ((([1, 1, 0, 1, 0, 1] : List (Fin 2)) ^ (k + 2)) +>
      (([1, 1, 0, 1, 0, 1, 1] : List (Fin 2)) +> default)))) [target]⊢⁺
      (((((l <+ era2WinR) <+ ([1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 0))) <+
        era2CounterR) {{{{B}}}}> default) :=
  conv_part2_raw k l

set_option maxRecDepth 200000 in
theorem conv_through (l : ListBlank (Fin 2)) (k : ℕ) :
    (((l <+ convLeftR) <+ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (k + 61))) {{{{B}}}}> default) [target]⊢⁺
      (((((l <+ era2PrefR) <+ ([1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 58))) <+
        era2CounterR) {{{{B}}}}> default) := by
  have h1 := conv_part1 (k + 61) l
  have h2 := conv_part2 (k + 58) (l <+ convRestR)
  rw [show k + 58 + 2 = k + 60 by ring, show k + 58 + 0 = k + 58 by ring] at h2
  have em : (l <+ convMidR) = ((l <+ convRestR) <+ convWinR) := by
    rw [ListBlank.append_append]
    rfl
  have ee : (l <+ era2PrefR) = ((l <+ convRestR) <+ era2WinR) := by
    rw [ListBlank.append_append]
    rfl
  rw [em] at h1
  rw [ee]
  rw [← wall_rot2] at h2
  exact h1.trans h2

set_option maxRecDepth 200000 in
theorem era2_counter_list : era2CounterR ++ [1] = wallR ^ 3 ++ counterR [] 3 := by
  decide

theorem era2_list (P : List (Fin 2)) (N : ℕ) :
    era2CounterR ++ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ N ++ ([1] ++ P)) =
      wallR ^ 3 ++ (counterR [] 3 ++ (fuelR ^ N ++ P)) := by
  have h : ([1] : List (Fin 2)) ++ (fuelR ^ N ++ P) = ([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ N ++ ([1] ++ P) :=
    rot_pow [1] [0, 1, 1, 1, 1] P N
  rw [← h, ← List.append_assoc, era2_counter_list, List.append_assoc]

theorem era2_std_eq (l : ListBlank (Fin 2)) (N : ℕ) :
    (((((l <+ era2PrefR) <+ ([1] : List (Fin 2))) <+ (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ N)) <+
        era2CounterR) {{{{B}}}}> default) =
      cfg ((l <+ era2PrefR) <+ fuelR ^ N) [] 3 3 := by
  unfold cfg
  simp only [ListBlank.append_append]
  rw [era2_list]

end AccelDeepSearch.Sobc
'''
open(sys.argv[1], "w").write(out)
print("ok", len(convLeftR), len(convMidR), len(era2PrefR), len(XR))
