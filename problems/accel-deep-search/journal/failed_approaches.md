# Failed Approaches — BB(6) certified-acceleration deep search and sibling-certificate transfer

- **`FAIL-001`**: Ligocki `Quick_Sim.py` (prover level max) proves zero rules on the shift-overflow bouncer counters `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` and `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` within 10 minutes; their halts near 10^42 steps (shok-ing/bb6, Dec 2026) need a counter-specific GPU engine.
- **`FAIL-002`**: No other start state of the shok-ing/bb6 table is on the 515 list (`triage/tables.py`), so that halting engine does not transfer to a third machine directly.
- **`FAIL-003`**: Modular obstruction for `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` (OBS-006). The 2-adic valuation `v2(X + 5)` over 2×10^4 eras is geometric (counts 10064, 5028, 2520, ...) and reaches 14, and `X mod 4` is uniform. The halting trigger is a genuine power-of-two problem.
- **`FAIL-004`**: Structured exposure law for S4 (OBS-007). Exposure start values show no visible recurrence; the problem is a power-of-two hit on a growing sequence.
- **`FAIL-005`**: Downsampled space-time diagrams of the unclassified holdouts (`sim/stdiag.c`) show only quadratic-span bell shapes and give no structure.
- **`FAIL-006`**: IBM quantum hardware. No known quantum speedup applies to proving halting or non-halting of a fixed machine, and certificate search (DFA/SAT) at the needed sizes is far beyond current noisy devices. Nothing was run.
