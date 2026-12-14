#!/usr/bin/env bash
set -uo pipefail
REPO="$1"; OUT="$2"; N="$3"; SECS="$4"
mkdir -p "$OUT"
cd "$REPO/upstream/cryptids/BusyBeaver/BB6/Accelerations"
for f in $(grep -l "^def highLevelNext" */*.lean); do
  base=$(basename "$f" .lean)
  mod="BusyBeaver.BB6.Accelerations.${f%.lean}"; mod="${mod//\//.}"
  cat > "$OUT/$base.lean" <<EOT
import $mod
open BusyBeaver.$base

partial def hlLoop (s : HighLevelState) (n N : Nat) : IO Unit := do
  if n ≥ N then IO.println s!"no halt in {N} high-level steps" else
  match highLevelNext s with
  | none => IO.println s!"HALT at high-level step {n}"
  | some s' =>
    if n % 1000 == 0 then IO.println s!"progress {n}"
    hlLoop s' (n + 1) N

def main : IO Unit := hlLoop highLevelStart 0 $N

#eval main
EOT
  echo "== $base" > "$OUT/$base.log"
  timeout "$SECS" "$REPO/scripts/check_lean.sh" "$OUT/$base.lean" >> "$OUT/$base.log" 2>&1
  echo "exit $?" >> "$OUT/$base.log"
done
