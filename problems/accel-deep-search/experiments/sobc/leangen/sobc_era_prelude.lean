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

