# Holdout #183 — IBM Heron preparation

[OBSERVATION] **Offline preparation complete: seven gates pass.** Frozen p*=1, 1,024-shot launch budget, modeled QPU usage 2.268804096 seconds. See the [preflight report](PREFLIGHT_REPORT.md) for evidence and the human-only launch command.

[OBSERVATION] Target: `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`, branch `bb6/holdout-183`. No live IBM Quantum job is authorized during this preparation.

[CONJECTURE] The blank-tape machine never halts. It remains unresolved; this experiment does not prove it.

[OBSERVATION] The million-step raw/RLE probe found no halt and no forbidden interior `0 [A:1] 0 ... 1` pattern. The first 50,000 transitions and 5,187 random-configuration transitions were cross-checked with zero mismatches. Simple block-language induction attempts have concrete counterexamples; see the [journal](journal/results.md).

[OBSERVATION] The canonical QAOA instance has 25 variables, 44 ZZ terms, and exact directed min-cut 1, with unique size-one cut `(B: 1[0]0) → (C: 1[0]1)`. The abstraction is already solved classically. A 24-variable conditional-minimum reduction is documented; hardware benchmarking retains the canonical 25-variable landscape.

[LEAN-LEMMA] `Holdout183.lib_ready : True` is a library-wiring sentinel, verified with no axioms. There is no Lean machine theorem. `MIN_AXIOM_AUDITS=1`.

## Commands

Run the fast deterministic, plain-Python cross-checks:

```bash
./problems/holdout-183/verify.sh
```

Create an ignored quantum environment with the pinned package versions:

```bash
./problems/holdout-183/experiments/setup_local_183.sh
```

Reproduce offline analysis with that environment's Python:

```bash
python problems/holdout-183/experiments/classical_183.py --steps 1000000
python problems/holdout-183/experiments/classical_audit_183.py
python problems/holdout-183/experiments/qaoa_183_local.py
python problems/holdout-183/experiments/evaluate_183.py
python problems/holdout-183/experiments/heron_183.py --shots 4096 --trajectories 128
python problems/holdout-183/experiments/preflight_qpu_check.py
```

[OBSERVATION] Optimization checkpoints under `/tmp` are resumed only after re-evaluating their energies. Complete preflight requires Nix and pinned Lean. Preflight creates a temporary toolchain view that adds `-j1`; it runs the original repository build, axiom audit, kernel replay, and single-file checker. On the prepared host, prepend `/tmp/bb183-tools` to PATH for portable Nix. Quantum dependencies are in `/tmp/bb183-venv`; the setup script can recreate them in ignored `scratch/holdout-183/venv`.

[OBSERVATION] The [preflight report](PREFLIGHT_REPORT.md) contains the measured depth/noise comparison, seven-gate receipt, estimated QPU usage, limitations, and the human launch command. The runner requires `--confirm-live`, a matching green receipt and source hashes, a clean branch, and an acceptable live backend calibration. The mission invokes only local `--dry-run`.

## Evidence and implementation

- [Classical raw simulator](experiments/sim_183.py), [streaming RLE probe](experiments/classical_183.py), [induction counterexamples](experiments/classical_audit_183.py).
- [Hamiltonian and exact min-cut](experiments/ctl_qubo_183.py), [exact local optimization](experiments/qaoa_183_local.py), [full-sample baseline evaluation](experiments/evaluate_183.py).
- [Heron topology/routing/noise](experiments/heron_183.py), [frozen configuration](experiments/qaoa_183_frozen_config.json), [resource guard](experiments/resource_guard.py).
- [Interlocked runner](experiments/run_ibm_183.py), [JSON schema](experiments/run_report.schema.json), [fail-closed preflight](experiments/preflight_qpu_check.py), [safety regressions](experiments/test_safety_183.py).
- [Evidence directory](experiments/evidence/), [handoff](HANDOFF.md), [mission specification](PRE_QPU_SPEC.md).

[OBSERVATION] Noisy MPS is an approximation with bond cap 64. Conditional measurement draws share independent noise trajectories; significance uses trajectory-level errors. Exact ideal statevector audits check routing, suppression and classical decoding. Billing, queue time, current backend availability and account price are not knowable exactly from the historical offline snapshot.
