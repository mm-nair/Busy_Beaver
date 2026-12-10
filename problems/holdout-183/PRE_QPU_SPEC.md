
# Pre-QPU 100% Readiness Mission — BB(6) Holdout #183 (`bb6/holdout-183`)

> **HARD GUARDRAILS (NEVER VIOLATE):**
> - **NO `sorry` IN LEAN** (nor `admit`, `sorryAx`, `native_decide`, `unsafe`, or custom `axiom` — not even in comments!)
> - **VERIFY ALL LEAN CAREFULLY** (`./scripts/check_lean.sh`, `./scripts/verify_all.sh --problem holdout-183`, `#print axioms` $\subseteq$ `{propext, Classical.choice, Quot.sound}`, and `MIN_AXIOM_AUDITS` updated whenever theorem count grows)
> - **DON'T EAT YOUR RAM** (hard cap **<= 8 GiB RSS** per process, **<= 10 GiB** total; never use `density_matrix` for `n > 12` qubits; `max_parallel_shots=1, max_parallel_experiments=1, max_memory_mb=8192`)
> - **ZERO LIVE IBM QPU SUBMISSIONS** during this `/goal` run (100% local verification & `--dry-run` only)

## Mission Objective
Prepare **everything** required to execute a zero-waste, publication-grade **IBM Quantum Heron QAOA** experiment on **BB(6) Holdout #183** (`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`, `BB6_holdouts_515.txt` index `183`) on branch `bb6/holdout-183` of `/home/chaeyun-kim/Busy_Beaver` — **without spending a single second of live IBM Quantum QPU time during this run**.

Live IBM Quantum time is expensive. Do not stop until every classical check, Hamiltonian audit, angle optimization, heavy-hex transpilation benchmark, noisy Heron simulation, shot-budget power calculation, dry-run execution, and automated Go/No-Go preflight gate passes at 100%.

---

## Mandatory Repository Rules (Non-Negotiable — Read First)
Before editing any file, read and strictly obey `/home/chaeyun-kim/Busy_Beaver/AGENTS.md` and `/home/chaeyun-kim/Busy_Beaver/CONTRIBUTING.md`:
1. **Branch & directory isolation**:
   - Work **only** on branch `bb6/holdout-183` (never commit to `main`).
   - Put all Holdout #183 code, reports, and journals strictly inside `problems/holdout-183/` (and Lean files, if Lean is available, strictly inside `formal/Holdout183/`).
   - **Never** modify `upstream/cryptids/`, `problems/holdout-623/`, `formal/Holdout623/`, or `scripts/verify_all.sh`.
2. **Hard QPU Safety Rule**:
   - **NEVER submit a live job to IBM Quantum during this `/goal` run.** All quantum runs must be local (`AerSimulator` / `StatevectorSampler` / `--dry-run`). Only prepare the exact, frozen, verified launch bundle and one-line command for the human to approve and execute afterward.
3. **Strict Lean & Verification Hygiene**:
   - Never put `sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, or line-initial `axiom` anywhere under `formal/` (not even in comments).
   - Keep `problems/holdout-183/verify.sh` fast (a few seconds) and 100% deterministic in plain `python3` (no Qiskit/network dependency required for `verify.sh`).
4. **Epistemic Rigor**:
   - Tag every mathematical claim in `problems/holdout-183/journal/` and reports with `[OBSERVATION]`, `[CONJECTURE]`, `[FALSIFIED]`, `[INFORMAL-PROOF]`, `[LEAN-LEMMA]`, or `[LEAN-MACHINE-THEOREM]`.
   - Cross-check every accelerated/macro simulator step-for-step against the raw Turing machine in `experiments/sim_183.py`.
   - Never conflate finite-step survival or heuristic estimates with a proof of non-halting.
5. **Strict RAM & Resource Limits (Non-Negotiable — Prevent OOM/Swap)**:
   - **Hard Memory Cap**: Cap every Python process to **<= 8 GiB RSS** and **<= 10 GiB** total across all child processes (never trigger swap). Enforce this programmatically via `resource.setrlimit(resource.RLIMIT_AS, ...)` or `ulimit -v 10485760` / `psutil` RSS assertions in every heavy script.
   - **No Parallel Statevector Duplication**: Always configure `AerSimulator` with `max_parallel_experiments=1, max_parallel_shots=1, max_memory_mb=8192` so Aer never allocates runaway simultaneous 25-qubit statevectors across CPU threads.
   - **Strictly Forbidden Simulator Methods**: **NEVER** use `method="density_matrix"` for `n > 12` qubits (25 qubits would allocate petabytes and instantly crash). For 25-qubit noisy simulations, use **Monte Carlo trajectories** (`method="statevector"` with shot-by-shot noise sampling) or `method="matrix_product_state"` with bounded `matrix_product_state_max_bond_dimension=64`.
   - **Streaming Classical Probes**: Never store full tape histories across 1,000,000 steps in memory; stream statistics online and cap classical probe working sets to `< 512 MiB`.
   - **Explicit Cleanup**: Call `gc.collect()` between multi-start / depth-sweep runs and never spawn unbounded multiprocessing pools.
6. **Git Cleanliness**:
   - Never commit `__pycache__/`, `.pyc`, `.venv/`, compiled binaries, or multi-MB JSON traces. Keep temporary large outputs in `/tmp/` or `scratch/`.

---

## Phase-by-Phase Execution Plan

### Phase 1: Classical Deep-Dive & "Should We Even Spend QPU Time?" Gate
Before investing in QPU execution, push the classical analysis of Holdout #183 (`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`) as far as possible:
1. Extend `problems/holdout-183/experiments/sim_183.py` (or add `macro_183.py`) to run to **1,000,000+ steps** and extract the exact RLE/block dynamics of interior `1`-blocks (`1^3, 1^7, 1^11, ...`) and `D`-visits.
2. Step-for-step cross-check any macro/accelerated simulator against the raw TM over the first `50,000` steps (`0` mismatches allowed).
3. Test whether `CONJ-183-03` (interior `0 [A:1] 0` with a `1` to the right never occurs) can be proved classically by a small two-sided DFA / macro-CTL / mod-4 block-length invariant, or if it exhibits genuine unbounded counter/Collatz-like obstructions.
4. Record every finding and falsified approach (`FAIL-183-*`) in `problems/holdout-183/journal/results.md`, `conjectures.md`, and `failed_approaches.md`.
   - *If Holdout #183 is resolved classically*, document the exact proof/halting witness immediately and flag whether the QPU run should be pivoted to a harder holdout or run as a benchmark.

### Phase 2: Exact Ising Hamiltonian Audit & Graph Compression
1. Audit `problems/holdout-183/experiments/ctl_qubo_183.py` (baseline: `25` interior qubits, `44` ZZ Ising couplings, exact Min-Cut `E = 1`, cut-edge `(B: 1[0]0) ---> (C: 1[0]1)`).
2. Test exact, lossless graph reductions (e.g., pruning zero-impact nodes or contracting degree-1 chains that preserve the exact s-t Min-Cut value and cut-edge set) to see if we can reduce qubit count or 2-qubit coupling count **without** trivializing the problem. Keep both the full 25-qubit canonical instance and any compressed variant clearly documented.
3. Write an automated mathematical equivalence test verifying:
   $$\left| H_C^{\text{Ising}}(z(x)) - \text{DirectCutSize}(x) \right| < 10^{-9}$$
   across **1,000 random bitstrings** PLUS the exact Edmonds-Karp global minimum bitstring.

### Phase 3: 100% Offline QAOA Optimization & Depth Sweep ($p = 1, 2, 3$)
Never burn IBM QPU seconds on an outer classical optimizer loop:
1. Build `problems/holdout-183/experiments/qaoa_183_local.py` (using a local Python venv with `qiskit`, `qiskit-aer`, `qiskit-ibm-runtime`, `scipy`, `numpy`).
2. Optimize QAOA angles $(\gamma^*, \beta^*)$ **100% locally** using multi-start optimization (at least 10 random restarts + analytical/grid initialization) for $p = 1$, $p = 2$, and (if runtime permits) $p = 3$.
3. Evaluate and tabulate for each $p$ (minimum `4,096` shots):
   - Random uniform baseline: mean energy, std, min energy, % hitting exact optimum after 1-flip polish.
   - Raw QAOA: mean energy, std, min energy, top-1% / top-5% quantile energy, statistical z-score vs. random baseline.
   - Hybrid QAOA + 1-flip greedy local polish: % of top-100 samples hitting exact global optimum `E = exact_min_cut` and recovering the exact CEGAR cut-edge(s).
4. Freeze the winning angle vectors $(\gamma^*, \beta^*)$ into `problems/holdout-183/experiments/qaoa_183_frozen_config.json`.

### Phase 4: Authentic IBM Heron Heavy-Hex Transpilation & Noisy Simulation Audit
1. Construct an authentic **IBM Heron heavy-hex coupling map** (matching `ibm_fez` / `ibm_torino` / `ibm_marrakesh` native basis `['cz', 'id', 'rz', 'sx', 'x']`).
2. Transpile the frozen $p = 1$ and $p = 2$ QAOA circuits with `generate_preset_pass_manager(optimization_level=3)` across at least **20 transpiler seeds** (`seed_transpiler = 0..19`) and pick the **lowest-CZ, lowest-2Q-depth** routed ISA circuit. Export its exact metrics:
   - Total `cz` count, `cz` depth, SWAP overhead vs. pre-routing, total circuit depth, active qubit count.
3. Simulate the **routed ISA circuit** on `AerSimulator` under a realistic **IBM Heron noise sweep**:
   - Nominal Heron: `cz_err = 0.0025`, `sq_err = 0.0003`, `readout_err = 0.015`.
   - Pessimistic/degraded Heron: `cz_err = 0.0050`, `sq_err = 0.0006`, `readout_err = 0.025`.
   - Ideal noiseless reference.
4. Choose the optimal $p^*$ that **maximizes real noisy signal-to-noise ratio** (raw energy gap vs. random baseline + hybrid-polished optimum hit rate under pessimistic noise).
5. Compute **shot-budget statistical power** for `1024`, `2048`, and `4096` shots (exact p-value / z-score of noisy QAOA beating random guessing) and estimate **IBM QPU wall-clock seconds** (including XY4 dynamical decoupling + Pauli twirling overhead) so the exact dollar/quota cost is known upfront.

### Phase 5: Production IBM Runner & Automated Go/No-Go Pre-Flight Gate
1. Build `problems/holdout-183/experiments/run_ibm_183.py`:
   - Loads frozen angles & transpiler seed from `qaoa_183_frozen_config.json`.
   - Uses `qiskit-ibm-runtime` `SamplerV2` with `XY4` dynamical decoupling and gate + measurement Pauli twirling enabled by default.
   - Supports `--dry-run` (local noisy + noiseless verification), `--backend`, `--shots`, `--out`, and prints estimated QPU time + asks for `--confirm-live` before submitting any live IBM job (safety interlock!).
   - Saves a complete reproducibility JSON bundle: UTC timestamp, git commit SHA, backend name, IBM Job ID, routed 2Q gate count & depth, raw counts, energy histogram, z-score vs. random baseline, hybrid-polished best energy, and decoded CEGAR cut-edges.
2. Build `problems/holdout-183/experiments/preflight_qpu_check.py` enforcing **all 7 hard Go/No-Go gates** (exits non-zero if ANY gate fails):
   - Gate 1: `problems/holdout-183/verify.sh` exits `0`.
   - Gate 2: QUBO vs. Ising equivalence error `< 1e-9` across 1,000 random bitstrings + global optimum.
   - Gate 3: Routed heavy-hex ISA circuit `cz_depth` and `cz_count` within safe Heron thresholds (fail if noise destroys signal).
   - Gate 4: Under **pessimistic** Heron noise (`cz_err = 0.005`), noisy QAOA beats random baseline mean energy by `> 5 sigma` AND hybrid polishing hits exact global optimum `E = exact_min_cut`.
   - Gate 5: `run_ibm_183.py --dry-run --shots 2048` exits `0` and produces a schema-valid JSON report.
   - Gate 6: `git -C upstream/cryptids status --porcelain` is empty, `formal/` has zero forbidden tokens (`sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, custom `axiom`), every Lean theorem in `formal/Holdout183/` is verified cleanly (via `./scripts/verify_all.sh --problem holdout-183` whenever Lean/Nix is installed, plus `#print axioms` audit), and no stray artifacts are staged.
   - Gate 7: Peak RSS memory measured during `preflight_qpu_check.py` and `--dry-run` stays strictly under **10 GiB** (`< 10240 MiB` total, `< 8192 MiB` single-process).
3. Write `problems/holdout-183/PREFLIGHT_REPORT.md` summarizing every gate result, comparison table ($p=1$ vs $p=2$, ideal vs nominal vs pessimistic noise), estimated QPU seconds, and the **exact copy-paste launch command** for the human to run when ready.

### Phase 6: Final Audit, Documentation & Clean Commit
1. Update `problems/holdout-183/HANDOFF.md`, `problems/holdout-183/README.md`, and `problems/holdout-183/journal/` (`results.md`, `conjectures.md`, `failed_approaches.md`).
2. Run both `./problems/holdout-183/verify.sh` and `preflight_qpu_check.py` from a clean state and confirm exit code `0`.
3. Verify `git status` is clean of temporary/binary/venv files, and commit your verified preparation work cleanly onto branch `bb6/holdout-183` (never to `main`).
4. Only when **every single gate in Phases 1–6 is verified green**, output a concise summary pointing to `PREFLIGHT_REPORT.md` and end with `<!-- GOAL_COMPLETE -->`.
