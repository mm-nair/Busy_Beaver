#!/usr/bin/env bash
set -euo pipefail

PROBLEM_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="$PROBLEM_DIR/experiments:${PYTHONPATH:-}"
export PYTHONDONTWRITEBYTECODE=1
ulimit -v 524288

python3 "$PROBLEM_DIR/experiments/sim_183.py" --verify
python3 "$PROBLEM_DIR/experiments/ctl_qubo_183.py" --verify
python3 "$PROBLEM_DIR/experiments/classical_183.py" --crosscheck-only --out /tmp/bb183-fast-crosscheck.json >/dev/null

echo "  OK: Holdout #183 (sim_183 + ctl_qubo_183 deterministic cross-checks passed)."
