#!/usr/bin/env bash
set -euo pipefail

PROBLEM_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="$PROBLEM_DIR/experiments:${PYTHONPATH:-}"

python3 "$PROBLEM_DIR/experiments/check_absorb.py"
