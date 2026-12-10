# Holdout #183 — offline pre-QPU report

[OBSERVATION] **GO: all seven offline engineering gates passed.** Zero live IBM Quantum jobs were submitted. Selected depth **p* = 1**, budget **1,024 hardware shots**, frozen backend **ibm_torino**.

[OBSERVATION] This is a benchmark of a classically solved 25-variable min-cut abstraction. The original Turing machine remains unresolved. A hardware result would not establish non-halting or quantum advantage; spending QPU quota is a human benchmark decision.

## Gate receipt

[OBSERVATION] Receipt timestamp `2026-12-10T06:38:53.610251+00:00`; source checkout HEAD recorded as `8da3ebbe0d5107ab923efa9f3dcadd60103be2ae`. The receipt and frozen config bind the exact Python sources, verification hook, dependency lock and circuit by SHA-256. The commit field is provenance at measurement time; source hashes remain the authoritative binding across the later evidence commit.

| Gate | Check | Result |
|---|---|---|
| 1 | Classical verification and million-step cross-check | PASS |
| 2 | Exact Hamiltonian and graph reduction | PASS |
| 3 | Frozen optimization and authentic heavy-hex routing | PASS |
| 4 | Pessimistic noisy signal and exact CEGAR recovery | PASS |
| 5 | Independent 2048-draw dry-run, schema and interlock | PASS |
| 6 | Pinned upstream, Lean build, axiom audit and kernel replay | PASS |
| 7 | Measured process-tree memory, hard limits and no swap | PASS |

## Classical decision gate

[OBSERVATION] 1,000,000 transitions, no halt; zero mismatches on the first 50,000 raw/RLE transitions and 5,187 additional random-configuration transitions. All 25 D visits read zero at the right boundary. The 12 isolated A1 visits had no one to their right. Exact checkpoint block lengths and gaps are in [classical.json](experiments/evidence/classical.json).

[FALSIFIED] Both the global minimum-one-block-length argument and the mod-4 argument fail. Even at D checkpoints, interior lengths include 6, 9, 13 and 22. The arbitrary D-boundary block tuple `[5,4,3]` reaches the forbidden interior A pattern in 82 steps. Local windows 1/2/3 reach abstract halting nodes with min-cuts 1/2/2. These obstructions do not rule out a stronger DFA invariant, and do not prove a Collatz reduction. See [failed approaches](journal/failed_approaches.md).

## Hamiltonian and exact reduction

[OBSERVATION] The canonical graph has 28 nodes, 50 directed edges, 25 unfixed variables and 44 ZZ terms. Direct cut, QUBO and Ising energies have maximum error **0** over 1,000 random strings plus the exact Edmonds–Karp minimum. The unique size-one cut is `(B: 1[0]0) → (C: 1[0]1)`; the optimum bitstring is `1111111111111101111111111` in Qiskit display order. The uniform energy has exact mean **13.25**, variance **4.8125**.

[INFORMAL-PROOF] Eliminating the uniquely minimizing leaf value preserves all minima under lifting: `x_parent(1−x_leaf)+2x_leaf = x_parent+(2−x_parent)x_leaf`, uniquely minimized at `x_leaf=0`. [OBSERVATION] The resulting 24-variable/43-coupling energy matches the conditional minimum on 1,000 reduced assignments. Higher-energy leaf assignments are excluded. The frozen hardware instance retains all 25 variables.

## Offline angle search and ideal sampling

[OBSERVATION] Each depth used 10 seeded random starts plus one analytical/grid start. Depth 1 used an 81-point grid followed by Nelder–Mead; depth 2 used COBYLA with up to 90 function evaluations per start. Expectations use exact backward causal cones (maximum 21 qubits at depth 2). These finite searches do not certify globally optimal angles. Depth 3 was omitted to keep the offline search bounded. All sample rows below use 4,096 draws; MPS sampling has bond cap 64.

| Sample | Mean energy | SD | Min | 1% / 5% quantiles | All draws polished optimum % | Top-100 polished optimum % |
|---|---:|---:|---:|---:|---:|---:|
| Uniform | 13.248779 | 2.199381 | 5 | 8 / 10 | 5.054 | 6.0 |
| p=1 | 8.043701 | 2.275312 | 2 | 3 / 4 | 3.149 | 10.0 |
| p=2 | 6.794922 | 2.177754 | 2 | 2 / 4 | 3.809 | 10.0 |

[OBSERVATION] In these ideal samples, uniform sampling followed by polishing has a higher overall optimum-hit rate than either QAOA depth. The top-100 statistic selects a different subset. The raw energy improvement therefore does not establish an advantage in overall exact-cut recovery.


[OBSERVATION] **p=1**: gamma `[0.9378144855802517]`, beta `[-0.4564270050999687]`; exact expectation `8.047862654799`. Independent full 25-qubit statevector verification of the routed, twirled, XY4 circuit disagrees by `9.97e-13`.

[OBSERVATION] **p=2**: gamma `[-1.175157048255239, 0.4756089064750453]`, beta `[-0.4084356853127985, 0.8793991331380674]`; exact expectation `6.661069477516`. Independent full 25-qubit statevector verification of the routed, twirled, XY4 circuit disagrees by `1.13e-12`.

## Authentic hardware routing

[OBSERVATION] Topology and instruction durations are from `qiskit_ibm_runtime.fake_provider.FakeTorino`, snapshot date `2025-02-26T15:26:08-05:00`: a real 133-qubit Heron device's induced connected 25-qubit patch, physical wires `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35]`. The snapshot is historical; no IBM account or current calibration was queried.

[OBSERVATION] Optimization level 3 was run for seeds 0–19 independently at both depths. Selection is lexicographic: CZ count, CZ depth, total depth, then seed. Swap-equivalent overhead is excess CZ/3 after optimization, not a count of literal SWAP operations.

| Depth | Seed | Pre-route CZ | Routed CZ | CZ depth | Excess CZ / swap equivalent | Total depth | Active qubits |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 11 | 88 | 199 | 58 | 111 / 37.000 | 178 | 25 |
| 2 | 5 | 176 | 445 | 107 | 269 / 89.667 | 335 | 25 |

## Routed noise sweep and selection

[OBSERVATION] The discrete noise unravelling agrees with the SDK channel matrices to below 2×10⁻¹⁵. A separate exact three-qubit dense reference agreed with 4,096 validation trajectories: total variation 0.00646 nominal and 0.01620 pessimistic. The full 25-qubit model uses bounded MPS. See [noise validation](experiments/evidence/noise_validation.json).

[OBSERVATION] Noise includes the requested average gate infidelities (converted to depolarizing parameters), symmetric readout errors, synthetic T1/T2, duration-dependent relaxation during gates and idle delays, and locally inserted XY4 and CZ/measurement Pauli twirling. Nominal: CZ 0.0025, SQ 0.0003, readout 0.015, T1/T2 250/150 μs. Pessimistic: CZ 0.005, SQ 0.0006, readout 0.025, T1/T2 150/100 μs. These are models, not current device calibration.

[OBSERVATION] Each noisy row integrates **128 independent noisy pure-state trajectories**, with 32 conditional measurement draws each (4,096 total). Reusing a trajectory induces correlations: significance uses the error across independent trajectory means plus the uniform-baseline sampling variance. Ideal rows use 4,096 independent draws from one prepared ideal state. The MPS bond cap is 64; truncation makes sampling approximate. Per-model discarded-weight diagnostics are preserved in JSON; the exact ideal statevector checks provide an independent reference, not a rigorous error bound for noisy MPS.

| Depth | Noise | Mean energy | SD | Cluster z vs uniform | Min | Top-100 optimum hits |
|---|---|---:|---:|---:|---:|---:|
| 1 | ideal | 8.081055 | 2.336922 | 103.209 | 2 | 12 / 100 |
| 1 | nominal | 9.079834 | 2.282475 | 56.861 | 2 | 8 / 100 |
| 1 | pessimistic | 9.828125 | 2.303244 | 42.030 | 2 | 10 / 100 |
| 2 | ideal | 6.751709 | 2.448916 | 126.495 | 1 | 28 / 100 |
| 2 | nominal | 9.454834 | 2.356820 | 34.642 | 2 | 6 / 100 |
| 2 | pessimistic | 10.782959 | 2.329124 | 24.240 | 3 | 1 / 100 |

[OBSERVATION] Among depths passing the ideal-reference and route limits, selected p*=1 maximizes pessimistic cluster z, with top-100 optimum hit rate as the tie-breaker. The required independent 2,048-draw dry-run and the minimum-budget 1,024-draw dry-run each pass schema, >5-sigma signal and exact cut recovery checks. The latter uses another independent seed; 1,024 is the least expensive validated budget. The full receipt records both results.

[OBSERVATION] Independent dry-run measurements: **1,024 draws — z=29.065, 7/100 polished optimum hits; 2,048 draws — z=37.355, 4/100 hits**. Both reports use new seeds and have null IBM Job IDs. See the complete [preflight receipt](experiments/evidence/preflight.json) and [1,024-draw report](experiments/evidence/dry_run_1024.json).

## Shot budget and QPU usage estimate

[OBSERVATION] The power projections below model independent future hardware shots using the noisy pilot marginal variance and an equal-sized independent uniform baseline. They are normal approximations conditioned on this pilot, not exact p-values or guarantees. Log p avoids numerical underflow.

| Hardware shots | Projected z | Approx. log(one-sided p) | Approx. power at 5σ | Estimated QPU seconds |
|---|---:|---:|---:|---:|
| 1024 | 34.425 | -597.013 | 1.000000 | 2.268804096 |
| 2048 | 48.685 | -1189.913 | 1.000000 | 2.537608192 |
| 4096 | 68.851 | -2375.367 | 1.000000 | 3.075216384 |

[OBSERVATION] **1,024-shot estimate: 2.268804096 QPU seconds**, calculated as `2 s + 1024 × (scheduled XY4/twirled circuit + reset + 250 μs rep_delay)`. Scheduled circuit `0.000010656000 s`; reset `0.000001848000 s`. The 32 twirling randomizations divide the shot budget and do not multiply it.

[OBSERVATION] This precise value is an estimate from historical durations, not exact billing or queue wall-clock time. Service subjobs, calibration changes, and account price/quota terms are unavailable offline; dollar cost is consequently unspecified. IBM documents the same estimate and its limitations in [Workload usage](https://quantum.cloud.ibm.com/docs/en/ibm-quantum-compute/estimate-job-run-time). The live runner rechecks native operations and calibration limits before submission.

## Memory and Lean audit

[OBSERVATION] Preflight peak process-tree RSS `1497.969 MiB`; largest process `819.566 MiB`; experiment process-tree swap `0.000 MiB`. Limits are 8,192 MiB address space per Python process and a monitored 10,240 MiB aggregate limit with headroom. Native-call high-water marks supplement polling. Aer uses one shot/experiment/thread at a time, at most 8,192 MiB, and MPS bond dimension at most 64. The independent channel validation uses a separate three-qubit dense reference; the 25-qubit instance uses pure statevectors and bounded MPS.

[LEAN-LEMMA] `Holdout183.lib_ready : True` is the only exported #183 theorem; it has no axioms. The pinned Lean build, `check_lean.sh`, axiom audit and `leanchecker` replay passed; `MIN_AXIOM_AUDITS=1`. The theorem checks library wiring only. The upstream checkout is clean at `ab67d842db2f8a93efec9419fcdcb9ed19f495df`; the entire formal source scan is clean.

## Reproduction and human launch command

[OBSERVATION] Classical verification needs plain Python only. Quantum dependencies are pinned in [requirements.lock](experiments/requirements.lock); [setup_local_183.sh](experiments/setup_local_183.sh) creates an ignored scratch environment. Nix plus the pinned Lean toolchain are required by the complete preflight. On this host, the portable Nix launcher is `/tmp/bb183-tools/nix`; prepend its directory to PATH when reproducing preflight.

```bash
./problems/holdout-183/verify.sh
/tmp/bb183-venv/bin/python problems/holdout-183/experiments/run_ibm_183.py --dry-run --shots 2048 --out /tmp/bb183-dry-run.json
PATH=/tmp/bb183-tools:$PATH /tmp/bb183-venv/bin/python problems/holdout-183/experiments/preflight_qpu_check.py --out /tmp/bb183-preflight.json
```

[OBSERVATION] **Prepared for human approval only; this command was not executed:**

```bash
/tmp/bb183-venv/bin/python /home/chaeyun-kim/Busy_Beaver/problems/holdout-183/experiments/run_ibm_183.py --backend ibm_torino --shots 1024 --out /tmp/bb183-live.json --confirm-live
```

[OBSERVATION] Live execution also requires a clean `bb6/holdout-183` checkout, the matching green receipt, frozen source/circuit hashes, configured IBM credentials, unchanged native connectivity, and current calibration inside the audited envelope. Supplying no mode exits 2 before creating a service. `--dry-run --confirm-live` is rejected. The prepared live path enables SamplerV2 XY4 and gate/measurement twirling. See IBM [DD options](https://quantum.cloud.ibm.com/docs/en/api/qiskit-ibm-runtime/options-dynamical-decoupling-options) and [twirling options](https://quantum.cloud.ibm.com/docs/en/api/qiskit-ibm-runtime/options-twirling-options).
