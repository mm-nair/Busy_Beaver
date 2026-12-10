#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EXPECTED_UPSTREAM_COMMIT="ab67d842db2f8a93efec9419fcdcb9ed19f495df"

CLEAN_BUILD=0
FRESH_CHECKER=0
SKIP_PROBES=0
FILTER_PROBLEM=""
FILTER_LEAN_LIB=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --clean) CLEAN_BUILD=1; shift ;;
    --fresh-checker) FRESH_CHECKER=1; shift ;;
    --skip-probes) SKIP_PROBES=1; shift ;;
    --problem)
      [[ $# -ge 2 ]] || { echo "ERROR: --problem requires a slug" >&2; exit 2; }
      FILTER_PROBLEM="$2"; shift 2 ;;
    --lean-lib)
      [[ $# -ge 2 ]] || { echo "ERROR: --lean-lib requires a library name" >&2; exit 2; }
      FILTER_LEAN_LIB="$2"; shift 2 ;;
    -h|--help)
      cat <<'EOF'
Usage: ./scripts/verify_all.sh [OPTIONS]

Options:
  --problem <slug>    Verify only problems/<slug>/ and its Lean library
  --lean-lib <Lib>    Verify only a specific Lean library (e.g. Holdout623, Shared)
  --clean             Remove formal/.lake/build before rebuilding
  --fresh-checker     Run `leanchecker --fresh` (full transitive replay)
  --skip-probes       Skip problem-local Python/C verify.sh hooks
EOF
      exit 0 ;;
    *)
      echo "ERROR: Unknown option: $1 (try --help)" >&2
      exit 2 ;;
  esac
done

if [[ -n "$FILTER_PROBLEM" && -n "$FILTER_LEAN_LIB" ]]; then
  echo "ERROR: Specify at most one of --problem or --lean-lib." >&2
  exit 2
fi

echo "=================================================================="
echo " Busy Beaver Research — Collaborative Verification Suite"
echo "=================================================================="

echo "[1/6] Auditing upstream/cryptids provenance and cleanliness..."
if [[ ! -f "$REPO_ROOT/upstream/cryptids/lakefile.toml" ]]; then
  echo "ERROR: upstream/cryptids is not initialized. Run ./scripts/setup_worktree.sh" >&2
  exit 1
fi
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
FORBIDDEN_HITS="$(
  find "$REPO_ROOT/formal" \
    -path "$REPO_ROOT/formal/.lake" -prune -o \
    -name '*.lean' -type f -print0 \
  | xargs -0 -r grep -nE '\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^[[:space:]]*axiom\b' || true
)"
if [[ -n "$FORBIDDEN_HITS" ]]; then
  echo "ERROR: Forbidden proof shortcut or axiom declaration detected in formal/!" >&2
  echo "$FORBIDDEN_HITS" >&2
  exit 1
fi
echo "  OK: Zero sorry/admit/axiom/native_decide/unsafe occurrences in formal/."

# Discover verification targets: tuples of (LEAN_LIB:MIN_AUDITS) and problem dirs.
LEAN_TARGETS=()
PROBLEM_DIRS=()

if [[ -n "$FILTER_PROBLEM" ]]; then
  PDIR="$REPO_ROOT/problems/$FILTER_PROBLEM"
  if [[ ! -f "$PDIR/problem.env" ]]; then
    echo "ERROR: Problem '$FILTER_PROBLEM' not found (missing $PDIR/problem.env)." >&2
    exit 1
  fi
  PROBLEM_SLUG="" LEAN_LIB="" MIN_AXIOM_AUDITS=0
  # shellcheck disable=SC1090
  source "$PDIR/problem.env"
  [[ -n "${LEAN_LIB:-}" ]] && LEAN_TARGETS+=("${LEAN_LIB}:${MIN_AXIOM_AUDITS:-1}")
  PROBLEM_DIRS+=("$PDIR")
elif [[ -n "$FILTER_LEAN_LIB" ]]; then
  MIN_AUD=1
  for envfile in "$REPO_ROOT"/problems/*/problem.env; do
    [[ -f "$envfile" ]] || continue
    [[ "$(basename "$(dirname "$envfile")")" == "_template" ]] && continue
    PROBLEM_SLUG="" LEAN_LIB="" MIN_AXIOM_AUDITS=0
    # shellcheck disable=SC1090
    source "$envfile"
    if [[ "${LEAN_LIB:-}" == "$FILTER_LEAN_LIB" ]]; then
      MIN_AUD="${MIN_AXIOM_AUDITS:-1}"
    fi
  done
  LEAN_TARGETS+=("${FILTER_LEAN_LIB}:${MIN_AUD}")
else
  if [[ -f "$REPO_ROOT/formal/Shared.lean" ]]; then
    LEAN_TARGETS+=("Shared:1")
  fi
  for envfile in "$REPO_ROOT"/problems/*/problem.env; do
    [[ -f "$envfile" ]] || continue
    PDIR="$(dirname "$envfile")"
    [[ "$(basename "$PDIR")" == "_template" ]] && continue
    PROBLEM_SLUG="" LEAN_LIB="" MIN_AXIOM_AUDITS=0
    # shellcheck disable=SC1090
    source "$envfile"
    [[ -n "${LEAN_LIB:-}" ]] && LEAN_TARGETS+=("${LEAN_LIB}:${MIN_AXIOM_AUDITS:-1}")
    PROBLEM_DIRS+=("$PDIR")
  done
fi

if [[ "$CLEAN_BUILD" -eq 1 ]]; then
  echo "[3/6] Cleaning formal/.lake/build (--clean requested)..."
  rm -rf "$REPO_ROOT/formal/.lake/build"
else
  echo "[3/6] Clearing root .olean files for selected targets to force fresh #print axioms output..."
  for spec in "${LEAN_TARGETS[@]}"; do
    lib="${spec%%:*}"
    rm -f "$REPO_ROOT/formal/.lake/build/lib/lean/${lib}.olean"
  done
fi

TARGETS_FILE="$(mktemp)"
PROBS_FILE="$(mktemp)"
trap 'rm -f "$TARGETS_FILE" "$PROBS_FILE"' EXIT
printf '%s\n' "${LEAN_TARGETS[@]}" > "$TARGETS_FILE"
if [[ ${#PROBLEM_DIRS[@]} -gt 0 ]]; then
  printf '%s\n' "${PROBLEM_DIRS[@]}" > "$PROBS_FILE"
fi

echo "[4/6] Building Lean targets, auditing axioms, running leanchecker & problem probes..."
nix develop "$REPO_ROOT" --command bash -s "$REPO_ROOT" "$FRESH_CHECKER" "$SKIP_PROBES" "$TARGETS_FILE" "$PROBS_FILE" <<'INNER'
set -euo pipefail
REPO_ROOT="$1"
FRESH_CHECKER="$2"
SKIP_PROBES="$3"
TARGETS_FILE="$4"
PROBS_FILE="$5"

export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

cd "$REPO_ROOT/formal"
echo "  Lean version: $(lean --version)"

while IFS=: read -r lib min_audits; do
  [[ -n "$lib" ]] || continue
  echo "  -> lake build $lib"
  lib_log="$(mktemp)"
  lake build "$lib" 2>&1 | tee "$lib_log"

  python3 - "$lib" "$min_audits" "$lib_log" <<'PY'
import re, sys
lib, min_audits, log_path = sys.argv[1], int(sys.argv[2]), sys.argv[3]
text = open(log_path).read()
if "sorryAx" in text:
    print(f"ERROR: sorryAx detected in transitive axiom closure of {lib}!", file=sys.stderr)
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches_with = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)
matches_none = re.findall(r"'([^']+)' does not depend on any axioms", text)
total_audited = len(matches_with) + len(matches_none)
if total_audited < min_audits:
    print(f"ERROR: {lib}: expected >= {min_audits} #print axioms matches, found {total_audited}", file=sys.stderr)
    sys.exit(1)
for thm, axs in matches_with:
    items = {a.strip() for a in axs.replace("\n", " ").split(",") if a.strip()}
    extra = items - allowed
    if extra:
        print(f"ERROR: {lib}: {thm} uses unexpected axioms {extra}", file=sys.stderr)
        sys.exit(1)
print(f"  OK: {lib}: audited {total_audited} theorem(s) ({len(matches_none)} axiom-free, min {min_audits}); all in {{propext, Classical.choice, Quot.sound}}.")
PY
  rm -f "$lib_log"
done < "$TARGETS_FILE"

echo "[5/6] Running Lean 4 kernel environment replay checker (leanchecker)..."
while IFS=: read -r lib _min_audits; do
  [[ -n "$lib" ]] || continue
  if [[ "$FRESH_CHECKER" -eq 1 ]]; then
    lake env leanchecker --fresh "$lib"
    echo "  OK: leanchecker --fresh $lib passed."
  else
    lake env leanchecker "$lib"
    echo "  OK: leanchecker $lib passed."
  fi
done < "$TARGETS_FILE"

echo "[6/6] Running problem-local cross-check probes..."
if [[ "$SKIP_PROBES" -eq 1 ]]; then
  echo "  SKIPPED (--skip-probes requested)."
else
  ran_any=0
  while IFS= read -r pdir; do
    [[ -n "$pdir" ]] || continue
    if [[ -f "$pdir/verify.sh" ]]; then
      bash "$pdir/verify.sh"
      ran_any=1
    fi
  done < "$PROBS_FILE"
  if [[ "$ran_any" -eq 0 ]]; then
    echo "  OK: No problem-local verify.sh hooks selected."
  fi
fi
INNER

echo "=================================================================="
echo " ALL VERIFICATION CHECKS PASSED SUCCESSFULLY"
echo "=================================================================="
