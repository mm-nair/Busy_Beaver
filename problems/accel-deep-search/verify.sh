#!/usr/bin/env bash
set -euo pipefail

PROBLEM_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SIM="$PROBLEM_DIR/experiments/sim"
cd "$SIM"
for m in s3 s2 s5; do
  python3 xcheck.py "$m" 60
done
echo "  OK: certified next functions (S2, S3, S5) match raw TM trajectories."
