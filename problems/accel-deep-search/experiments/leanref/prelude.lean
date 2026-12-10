notation "ℕ" => Nat
def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | a :: s => (a + 1) :: s
def bumpHeadBy : ℕ → List ℕ → List ℕ
  | 0, s => s
  | k + 1, s => bumpHeadBy k (bumpHead s)
