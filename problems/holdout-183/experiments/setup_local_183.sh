#!/usr/bin/env bash
set -euo pipefail
ulimit -v 8388608
EXPERIMENT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$EXPERIMENT_DIR/../../.." && pwd)"
BB183_VENV="${BB183_VENV:-$REPO_ROOT/scratch/holdout-183/venv}"
uv venv --python 3.12 "$BB183_VENV"
uv pip sync --python "$BB183_VENV/bin/python" "$EXPERIMENT_DIR/requirements.lock"
printf 'Python for offline experiments: %s/bin/python\n' "$BB183_VENV"
