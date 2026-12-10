
partial def loop (s : State) (n N rep : Nat) : IO Unit := do
  if n ≥ N then IO.println s!"no halt in {N}" else
  match next s with
  | none => IO.println s!"HALT at macro step {n}"
  | some s' =>
    if n % rep == 0 then IO.println s!"{n} {s'.summary}"
    loop s' (n+1) N rep

def main (args : List String) : IO Unit := do
  loop start 0 args[0]!.toNat! args[1]!.toNat!
