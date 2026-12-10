# Holdout #183 — completed offline handoff

[OBSERVATION] All seven preflight gates pass from clean source commit `8da3ebbe0d5107ab923efa9f3dcadd60103be2ae` on `bb6/holdout-183`. The final documentation/evidence commit retains those exact sources, bound by SHA-256. **Zero live IBM Quantum jobs were submitted. A green receipt does not authorize an agent to submit a live job during this goal.**

[OBSERVATION] Frozen selection: **p*=1**, canonical **25 variables / 44 ZZ couplings**, Heron/Torino physical patch, transpiler seed **11**, **199 CZ gates / CZ depth 58**. Recommended launch budget **1,024 shots**; modeled QPU usage **2.268804096 seconds**. Actual billing, queue time, account cost and current calibration are not determined offline.

[OBSERVATION] Pessimistic sweep: p=1 mean energy 9.828125 vs uniform mean 13.25, trajectory-adjusted z 42.03, 10/100 top samples polished to the exact CEGAR cut. p=2: mean 10.782959, 1/100. The independent 1,024-draw dry-run has z 29.065, 7/100 optimum hits; the required 2,048-draw check has z 37.355, 4/100 hits. Both are schema-valid and have zero live submissions. All noisy full-instance runs use bounded MPS, 128 independent noise trajectories and conditional measurements with cluster-level inference. MPS truncation remains an approximation.

[OBSERVATION] Exact ideal causal-cone energies are 8.047862654799 (p=1), 6.661069477516 (p=2), from 10 random starts plus analytical/grid initialization at each depth. Independent routed 25-qubit statevector checks, including XY4, Pauli twirling and classical wiring, agree at about 10⁻¹². Twenty transpiler seeds were checked per depth. Discrete noise sampling matches channel matrices below 2×10⁻¹⁵ and an independent three-qubit dense reference; full 25-qubit simulation uses pure statevectors and bounded MPS.

[OBSERVATION] Classical work: 1,000,000 transitions without halt or forbidden interior A1 pattern; 50,000 raw/RLE transitions plus 5,187 random transitions matched exactly. D visited 25 times, always reading zero at the right boundary. Simple block-language proposals have concrete counterexamples; see FAIL-183-03–05. Window-2/3 min-cuts are 2, correcting the old handoff. A lossless 24-variable minimizer reduction exists, but hardware retains the full canonical instance.

[LEAN-LEMMA] `Holdout183.lib_ready : True` is the only exported theorem; it has no axioms and passes pinned Lean build, single-file check and kernel replay. `MIN_AXIOM_AUDITS=1` remains correct. **The original machine remains unresolved; there is no Lean machine theorem.**

[OBSERVATION] Clean preflight measured peak aggregate RSS **1497.969 MiB**, largest process **819.566 MiB**, experiment swap **0 MiB**. An earlier optimization was terminated on swapped pages and resumed from re-evaluated checkpoints (FAIL-183-07). Large downloaded tools were moved from tmpfs into ignored `scratch/holdout-183/tools`. The original upstream source is clean at the pinned commit; no shared verification script was edited.

## Review and reproduce

- Read [PREFLIGHT_REPORT.md](PREFLIGHT_REPORT.md), [the gate receipt](experiments/evidence/preflight.json), and the [frozen config](experiments/qaoa_183_frozen_config.json).
- Run `./problems/holdout-183/verify.sh` with plain Python. Full preflight: `PATH=/tmp/bb183-tools:$PATH /tmp/bb183-venv/bin/python problems/holdout-183/experiments/preflight_qpu_check.py --out /tmp/bb183-preflight.json`.
- The quantum environment is `/tmp/bb183-venv`; recreate it with `experiments/setup_local_183.sh`. Portable Nix is `/tmp/bb183-tools/nix`. Preflight constructs a temporary single-worker view of the pinned Lean toolchain, preserving all proof and kernel checks.
- Runtime's frozen options enable XY4 and active gate/measurement Pauli twirling. Live launch rejects changed source/evidence/circuit hashes, mismatched package versions, a dirty/wrong branch, a non-green receipt, backend changes, and calibration outside the audited envelope.
- The only next action is human review of the report's launch command. **Do not execute `--confirm-live` in this goal.** The abstract cut is already solved classically; any approved QPU run is a hardware benchmark, not a non-halting proof or demonstrated quantum advantage.
