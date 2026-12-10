#!/usr/bin/env bash
set -euo pipefail

PROBLEM_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="$PROBLEM_DIR/experiments:${PYTHONPATH:-}"

PROBES=(
  transducer_decomposition_probe.py
  era_and_underflow_probe.py
  msb_and_close_approach_probe.py
  backward_tree_and_psi_probe.py
  era_halting_fiber_probe.py
  multi_era_backward_and_invariants_probe.py
  era_closed_form_and_collision_probe.py
  symbolic_itinerary_and_gap_probe.py
  bottcher_and_structural_separation_probe.py
  phase8_telescoping_and_bottcher_probe.py
  phase8_halting_and_cone_probe.py
  phase8c_multi_era_and_diophantine_probe.py
)

for probe in "${PROBES[@]}"; do
  python3 "$PROBLEM_DIR/experiments/$probe" >/dev/null
done
echo "  OK: Holdout #623 (${#PROBES[@]} independent Python cross-check probes passed)."
