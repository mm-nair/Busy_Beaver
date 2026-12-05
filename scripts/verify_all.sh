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

echo "[4/6] Building all Holdout623 Lean 4 modules and auditing transitive axioms..."
BUILD_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG"' EXIT

nix develop "$REPO_ROOT" --command bash -c '
  export PATH="$HOME/.elan/bin:$PATH"
  cd "'"$REPO_ROOT"'/formal"
  echo "  Lean version: $(lean --version)"
  lake build
' 2>&1 | tee "$BUILD_LOG"

AXIOM_LINES="$(grep "depends on axioms:" "$BUILD_LOG" || true)"
AXIOM_COUNT="$(printf "%s\n" "$AXIOM_LINES" | grep -c "depends on axioms:" || true)"
if [[ "$AXIOM_COUNT" -lt 144 ]]; then
  echo "ERROR: Expected >= 144 #print axioms lines, got $AXIOM_COUNT" >&2
  exit 1
fi
if printf "%s\n" "$AXIOM_LINES" | grep -E 'sorryAx'; then
  echo "ERROR: sorryAx detected in transitive axiom closure!" >&2
  exit 1
fi
# Check every single axiom line uses only propext, Classical.choice, Quot.sound
BAD_AXIOMS="$(nix develop "$REPO_ROOT" --command python3 -c '
import re, sys
text = open(sys.argv[1]).read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'\''([^'\'']+)'\'' depends on axioms: \[([^\]]*)\]", text, re.S)
if len(matches) < 144:
    print(f"Expected >=144 matches, found {len(matches)}")
    sys.exit(1)
for thm, axs in matches:
    items = {a.strip() for a in axs.replace("\n", " ").split(",") if a.strip()}
    extra = items - allowed
    if extra:
        print(f"{thm}: unexpected axioms {extra}")
        sys.exit(1)
print(f"  OK: Audited {len(matches)} theorems; all use subset of {{propext, Classical.choice, Quot.sound}}.")
' "$BUILD_LOG")" || { echo "$BAD_AXIOMS" >&2; exit 1; }
echo "$BAD_AXIOMS"

echo "[5/6] Running Lean 4 kernel environment replay checker (leanchecker)..."
if [[ "$FRESH_CHECKER" -eq 1 ]]; then
  nix develop "$REPO_ROOT" --command bash -c '
    export PATH="$HOME/.elan/bin:$PATH"
    cd "'"$REPO_ROOT"'/formal"
    lake env leanchecker --fresh Holdout623
  '
  echo "  OK: leanchecker --fresh Holdout623 passed (full transitive replay)."
else
  nix develop "$REPO_ROOT" --command bash -c '
    export PATH="$HOME/.elan/bin:$PATH"
    cd "'"$REPO_ROOT"'/formal"
    for mod in Holdout623.StateInvariant Holdout623.Parity Holdout623.Shield \
               Holdout623.Lyapunov Holdout623.Sibling568 Holdout623.Cascade \
               Holdout623.Transducer Holdout623.RelatedCryptids \
               Holdout623.SingleLayer Holdout623.Underflow Holdout623.Era \
               Holdout623.Valuation Holdout623.GrowthAndAutomata \
               Holdout623.RecoveryAndBackward Holdout623.EraFiber \
               Holdout623.EraReturnMap Holdout623; do
      lake env leanchecker "$mod"
    done
  '
  echo "  OK: leanchecker passed on all 17 Holdout623 modules."
fi

echo "[6/6] Running independent Python cross-check & transducer/era/automata verification..."
nix develop "$REPO_ROOT" --command python3 "$REPO_ROOT/experiments/transducer_decomposition_probe.py" >/dev/null
nix develop "$REPO_ROOT" --command python3 "$REPO_ROOT/experiments/era_and_underflow_probe.py" >/dev/null
nix develop "$REPO_ROOT" --command python3 "$REPO_ROOT/experiments/msb_and_close_approach_probe.py" >/dev/null
nix develop "$REPO_ROOT" --command python3 "$REPO_ROOT/experiments/backward_tree_and_psi_probe.py" >/dev/null
nix develop "$REPO_ROOT" --command python3 "$REPO_ROOT/experiments/era_halting_fiber_probe.py" >/dev/null
nix develop "$REPO_ROOT" --command python3 "$REPO_ROOT/experiments/multi_era_backward_and_invariants_probe.py" >/dev/null
nix develop "$REPO_ROOT" --command python3 "$REPO_ROOT/experiments/era_closed_form_and_collision_probe.py" >/dev/null
echo "  OK: Independent Python cross-checks passed."

echo "=================================================================="
echo " ALL VERIFICATION CHECKS PASSED SUCCESSFULLY"
echo "=================================================================="
