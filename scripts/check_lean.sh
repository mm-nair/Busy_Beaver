#!/usr/bin/env bash
set -euo pipefail

# Fast single-file Lean 4 typechecker that reuses precompiled .olean caches
# without incurring full Lake graph overhead (especially helpful on HDDs).
#
# Usage:
#   ./scripts/check_lean.sh formal/Holdout623/Parity.lean

if [[ $# -lt 1 ]]; then
  echo "Usage: $0 <path/to/File.lean> [extra lean flags...]" >&2
  exit 2
fi

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TARGET_FILE="$1"
shift

if [[ ! -f "$TARGET_FILE" ]]; then
  if [[ -f "$REPO_ROOT/$TARGET_FILE" ]]; then
    TARGET_FILE="$REPO_ROOT/$TARGET_FILE"
  else
    echo "ERROR: Lean file not found: $TARGET_FILE" >&2
    exit 1
  fi
fi

TOOLCHAIN="$(tr -d '[:space:]' < "$REPO_ROOT/formal/lean-toolchain")"
TOOLCHAIN_DIR="${TOOLCHAIN//\//--}"
TOOLCHAIN_DIR="${TOOLCHAIN_DIR//:/---}"

if [[ -x "$HOME/.elan/toolchains/$TOOLCHAIN_DIR/bin/lean" ]]; then
  LEAN_BIN="$HOME/.elan/toolchains/$TOOLCHAIN_DIR/bin/lean"
elif command -v lean >/dev/null 2>&1; then
  LEAN_BIN="$(command -v lean)"
else
  echo "ERROR: Could not find Lean binary for toolchain '$TOOLCHAIN'." >&2
  exit 1
fi

LEAN_PATHS=()
for dir in "$REPO_ROOT"/upstream/cryptids/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d "$dir" ]] && LEAN_PATHS+=("$dir")
done
[[ -d "$REPO_ROOT/upstream/cryptids/.lake/build/lib/lean" ]] && \
  LEAN_PATHS+=("$REPO_ROOT/upstream/cryptids/.lake/build/lib/lean")
[[ -d "$REPO_ROOT/formal/.lake/build/lib/lean" ]] && \
  LEAN_PATHS+=("$REPO_ROOT/formal/.lake/build/lib/lean")

if [[ ${#LEAN_PATHS[@]} -eq 0 ]]; then
  echo "ERROR: No .lake/build/lib/lean directories found. Run ./scripts/setup_worktree.sh or lake build first." >&2
  exit 1
fi

IFS=":"
export LEAN_PATH="${LEAN_PATHS[*]}"
unset IFS

exec "$LEAN_BIN" "$@" "$TARGET_FILE"
