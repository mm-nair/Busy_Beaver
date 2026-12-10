#!/usr/bin/env bash
set -euo pipefail

PROBLEM_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="$PROBLEM_DIR/experiments:${PYTHONPATH:-}"

# Add fast, deterministic cross-check probes below (keep runtime bounded).
echo "  OK: BB(6) Odometer Stack-Digit Holdout (no Python probes registered yet)."
