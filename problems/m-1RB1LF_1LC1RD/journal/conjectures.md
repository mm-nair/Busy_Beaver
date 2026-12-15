# Conjectures — BB(6) Holdout #10

- **`CONJ-001`** `[CONJECTURE]`: #10 never halts. The halting gate is structurally unreachable rather than Collatz-hard: no tested macro branch halts (`OBS-004`), including all parities of the 2-block count and of the prefix counters.

- **`CONJ-002`** `[CONJECTURE]`: starting from any R-config whose tape has no interior gap of three or more zeros, the machine never halts, and every later R-config again has no such gap. Evidence: `OBS-004`.

- **`CONJ-003`** `[CONJECTURE]`: a two-DFA closed tape language for #10 exists (macro transitions depend only on residues, `OBS-002`/`OBS-004`), but needs at least 11 states per side when started from the step-2000 configuration (`OBS-006`).

- **`CONJ-004`** `[CONJECTURE]`: the reachable prefix stacks `P` form a regular token language over `{3k, 3, 2, 5, 8}` (shapes like `3k? 3? (2^+ (5 3 | 8))*`). Evidence: shape BFS in `experiments/shapebfs.py`.
