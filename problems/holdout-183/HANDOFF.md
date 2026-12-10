# Holdout #183 handoff — active offline preparation

[OBSERVATION] Branch `bb6/holdout-183`; the original staged problem registration/scaffold is retained. All new work is inside this problem directory. No live IBM job was submitted. A green receipt is not authorization for an agent to launch a job during this goal.

[OBSERVATION] Completed: million-step streaming analysis; 50,000 raw/RLE transitions plus 5,187 seeded random transitions matched; exact Hamiltonian audit on 1,001 assignments; exact conditional-minimum reduction to 24 variables; full canonical 25-variable instance retained. The machine remains unresolved. See the journal's explicit counterexamples; window-2/3 min-cuts are 2, correcting the old handoff's value 1.

[LEAN-LEMMA] The existing `Holdout183.lib_ready : True` is the only #183 theorem. Pinned Lean build, no-axiom audit, `check_lean.sh -j1`, and kernel replay pass. The temporary single-worker toolchain view fixes default Lean thread creation under the 8 GiB address-space limit; no shared verification script was edited.

[OBSERVATION] Offline angle search completed: 10 random restarts plus grid/analytical initialization at each depth, exact expectations approximately 8.047862655 (p=1) and 6.661069478 (p=2). Both routed full-statevector expectation checks match at about 10⁻¹², including XY4, Pauli twirling and classical bit wiring. Twenty transpiler seeds per depth select seed 11 / 199 CZ / CZ depth 58 at p=1, and seed 5 / 445 CZ / CZ depth 107 at p=2.

[OBSERVATION] Current quantum work: `experiments/heron_183.py --shots 4096 --trajectories 128`; log `/tmp/bb183-heron.log`. Depth 1 is finished: nominal mean 9.079834; pessimistic mean 9.828125, cluster z 42.03, 10/100 top samples polish to the exact cut. Depth 2 noise sampling is running. Noisy conditional draws use 128 independent trajectories and cluster-level inference. Ideal draws are iid from one prepared MPS state. MPS bond cap 64 is an approximation, not a certified noisy-state error bound.

[OBSERVATION] The faster discrete-noise unravelling matches channel matrices below 2×10⁻¹⁵ and an independent three-qubit dense reference (TV 0.00646 / 0.01620). Full 25-qubit simulation never uses a dense mixed-state method. Heavy scripts enforce resource limits and guard swap; one early optimization was terminated on observed swapped pages and resumed from re-evaluated checkpoints. Large tool downloads were moved from tmpfs to ignored `scratch/holdout-183/tools`, preserving `/tmp/bb183-tools` as a symlink.

## Remaining steps

1. Let the current Heron sweep finish. It writes `experiments/evidence/heron.json` and `experiments/qaoa_183_frozen_config.json`.
2. Run `/tmp/bb183-venv/bin/python problems/holdout-183/experiments/seal_bundle_183.py` after code/evidence are final. Sources, package versions and evidence are bound by hashes; source edits require resealing and a matching new receipt. Changes to the four simulation sources require rerunning the corresponding evidence.
3. Run `PATH=/tmp/bb183-tools:$PATH /tmp/bb183-venv/bin/python problems/holdout-183/experiments/preflight_qpu_check.py --out /tmp/bb183-preflight.json`. It performs an independent 2,048-draw dry-run, negative safety tests, full Lean verification, and all seven gates. Do not weaken failures.
4. Archive the passing receipt and small dry-run JSON under `experiments/evidence/`, generate `PREFLIGHT_REPORT.md` with `generate_report_183.py`, and update this handoff/journal with final p*, modeled QPU seconds, memory and gate outcomes.
5. Stage only the #183 preparation plus its already staged registration; verify clean diffs and commit on this branch. Rerun the required fast verification and preflight from a clean checkout, writing temporary outputs outside git.
6. Mark the existing goal complete only after all requirements pass and the commit is clean. Keep the launch command for the human; never run `--confirm-live` in this goal.

[OBSERVATION] Package environment: `/tmp/bb183-venv` (Python 3.12); portable Nix: `/tmp/bb183-tools/nix`; pinned Lean/tool caches are outside tracked files. Recreate the quantum environment with `experiments/setup_local_183.sh`. The SDK's QASM2 loader requires `LEGACY_CUSTOM_INSTRUCTIONS` for exported `sx` gates; the runner includes it.
