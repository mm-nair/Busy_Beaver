#!/usr/bin/env bash
set -euo pipefail

# Initializes the read-only upstream/cryptids submodule in a fresh clone or
# linked git worktree, and shares the main checkout's precompiled
# upstream/cryptids/.lake cache (~7.7 GB) via symlink when available.

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
GIT_DIR="$(git -C "$REPO_ROOT" rev-parse --path-format=absolute --git-dir)"
GIT_COMMON_DIR="$(git -C "$REPO_ROOT" rev-parse --path-format=absolute --git-common-dir)"

MAIN_ROOT=""
if [[ "$GIT_DIR" != "$GIT_COMMON_DIR" ]]; then
  MAIN_ROOT="$(cd "$GIT_COMMON_DIR/.." && pwd)"
  echo "Detected linked git worktree."
  echo "  Worktree root: $REPO_ROOT"
  echo "  Main checkout: $MAIN_ROOT"
fi

if [[ ! -f "$REPO_ROOT/upstream/cryptids/lakefile.toml" ]]; then
  echo "Initializing upstream/cryptids submodule..."
  if [[ -n "$MAIN_ROOT" && -d "$MAIN_ROOT/upstream/cryptids/.git" || -n "$MAIN_ROOT" && -f "$MAIN_ROOT/upstream/cryptids/.git" ]]; then
    git -C "$REPO_ROOT" submodule update --init --reference "$MAIN_ROOT/upstream/cryptids" upstream/cryptids
  else
    git -C "$REPO_ROOT" submodule update --init upstream/cryptids
  fi
else
  echo "upstream/cryptids submodule already initialized."
fi

if [[ -n "$MAIN_ROOT" && -d "$MAIN_ROOT/upstream/cryptids/.lake" ]]; then
  TARGET_LAKE="$REPO_ROOT/upstream/cryptids/.lake"
  if [[ -L "$TARGET_LAKE" ]]; then
    echo "upstream/cryptids/.lake symlink already present -> $(readlink "$TARGET_LAKE")"
  elif [[ -e "$TARGET_LAKE" ]]; then
    echo "upstream/cryptids/.lake already exists locally (not replacing)."
  else
    ln -s "$MAIN_ROOT/upstream/cryptids/.lake" "$TARGET_LAKE"
    echo "Symlinked upstream/cryptids/.lake -> $MAIN_ROOT/upstream/cryptids/.lake (shared read-only cache)."
  fi
fi

echo "Verifying upstream/cryptids cleanliness..."
if [[ -n "$(git -C "$REPO_ROOT/upstream/cryptids" status --porcelain)" ]]; then
  echo "WARNING: upstream/cryptids has local modifications!" >&2
  git -C "$REPO_ROOT/upstream/cryptids" status --short >&2
  exit 1
fi
echo "OK: Worktree is ready. Upstream commit: $(git -C "$REPO_ROOT/upstream/cryptids" rev-parse HEAD)"
