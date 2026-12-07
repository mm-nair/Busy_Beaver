#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EXPECTED_UPSTREAM_COMMIT="ab67d842db2f8a93efec9419fcdcb9ed19f495df"

CLEAN_BUILD=0
FRESH_CHECKER=0
for arg in "$@"; do
  case "$arg" in
    --clean) CLEAN_BUILD=1 ;;
    --fresh-checker) FRESH_CHECKER=1 ;;
    *)
      echo "Usage: $0 [--clean] [--fresh-checker]" >&2
      exit 2
      ;;
  esac
done

echo "=================================================================="
echo " BB(6) Holdout #623 — Independent Research Verification Suite"
echo "=================================================================="

echo "[1/6] Auditing upstream/cryptids provenance and cleanliness..."
ACTUAL_COMMIT="$(git -C "$REPO_ROOT/upstream/cryptids" rev-parse HEAD)"
if [[ "$ACTUAL_COMMIT" != "$EXPECTED_UPSTREAM_COMMIT" ]]; then
  echo "ERROR: upstream/cryptids HEAD ($ACTUAL_COMMIT) != expected ($EXPECTED_UPSTREAM_COMMIT)" >&2
  exit 1
fi
if [[ -n "$(git -C "$REPO_ROOT/upstream/cryptids" status --porcelain)" ]]; then
  echo "ERROR: upstream/cryptids has local modifications!" >&2
  git -C "$REPO_ROOT/upstream/cryptids" status --short >&2
  exit 1
fi
echo "  OK: upstream/cryptids is clean at $ACTUAL_COMMIT."

echo "[2/6] Scanning formal/ for forbidden constructs (sorry, admit, axiom, native_decide, unsafe)..."
if grep -rnE '\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^[[:space:]]*axiom\b' \
    "$REPO_ROOT/formal/Holdout623.lean" "$REPO_ROOT/formal/Holdout623/"; then
  echo "ERROR: Forbidden proof shortcut or axiom declaration detected in formal/!" >&2
  exit 1
fi
echo "  OK: Zero sorry/admit/axiom/native_decide/unsafe occurrences in formal/."

if [[ "$CLEAN_BUILD" -eq 1 ]]; then
  echo "[3/6] Cleaning formal/.lake/build (--clean requested)..."
  rm -rf "$REPO_ROOT/formal/.lake/build"
else
  echo "[3/6] Touching formal/Holdout623.lean to force fresh #print axioms output..."
  rm -f "$REPO_ROOT/formal/.lake/build/lib/lean/Holdout623.olean"
fi

echo "[4/6] Building all Holdout623 Lean 4 modules, auditing axioms, running leanchecker & Python probes..."
BUILD_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG"' EXIT

nix develop "$REPO_ROOT" --command bash -c '
  set -euo pipefail
  export PATH="$HOME/.elan/bin:$PATH"
  cd "'"$REPO_ROOT"'/formal"
  echo "  Lean version: $(lean --version)"
  lake build 2>&1 | tee "'"$BUILD_LOG"'"

  python3 - "'"$BUILD_LOG"'" <<'\''PY'\''
import re, sys
text = open(sys.argv[1]).read()
if "sorryAx" in text:
    print("ERROR: sorryAx detected in transitive axiom closure!", file=sys.stderr)
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'\''([^'\'']+)'\'' depends on axioms: \[([^\]]*)\]", text, re.S)
if len(matches) < 189:
    print(f"ERROR: Expected >=189 #print axioms matches, found {len(matches)}", file=sys.stderr)
    sys.exit(1)
for thm, axs in matches:
    items = {a.strip() for a in axs.replace("\n", " ").split(",") if a.strip()}
    extra = items - allowed
    if extra:
        print(f"ERROR: {thm}: unexpected axioms {extra}", file=sys.stderr)
        sys.exit(1)
print(f"  OK: Audited {len(matches)} theorems; all use subset of {{propext, Classical.choice, Quot.sound}}.")
PY

  echo "[5/6] Running Lean 4 kernel environment replay checker (leanchecker)..."
  export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
  if [[ "'"$FRESH_CHECKER"'" -eq 1 ]]; then
    lake env leanchecker --fresh Holdout623
    echo "  OK: leanchecker --fresh Holdout623 passed (full transitive replay)."
  else
    lake env leanchecker Holdout623
    echo "  OK: leanchecker Holdout623 passed (parallel replay of all 20 Holdout623 modules)."
  fi

  echo "[6/6] Running independent Python cross-check & transducer/era/automata verification..."
  export PYTHONPATH="'"$REPO_ROOT"'/experiments:${PYTHONPATH:-}"
  for probe in transducer_decomposition_probe.py \
               era_and_underflow_probe.py \
               msb_and_close_approach_probe.py \
               backward_tree_and_psi_probe.py \
               era_halting_fiber_probe.py \
               multi_era_backward_and_invariants_probe.py \
               era_closed_form_and_collision_probe.py \
               symbolic_itinerary_and_gap_probe.py \
               bottcher_and_structural_separation_probe.py \
               phase8_telescoping_and_bottcher_probe.py \
               phase8_halting_and_cone_probe.py \
               phase8c_multi_era_and_diophantine_probe.py; do
    python3 "'"$REPO_ROOT"'/experiments/$probe" >/dev/null
  done
'
echo "  OK: Independent Python cross-checks passed."

echo "=================================================================="
echo " ALL VERIFICATION CHECKS PASSED SUCCESSFULLY"
echo "=================================================================="
