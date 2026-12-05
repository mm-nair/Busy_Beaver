# Research Journal — BB(6) Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`)

## Epistemic & Verification Status Tags

To strictly prevent false claims or silent promotion of heuristic observations into mathematical theorems, every statement in this research journal and codebase carries an explicit status tag:

- **`[UPSTREAM-VERIFIED]`**: Kernel-verified in upstream `google-deepmind/cryptids` (commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df`) or `ccz181078/busycoq` (`BB6` branch).
- **`[OBSERVATION]`**: Computationally observed pattern on a bounded simulation or finite test domain (e.g., `OBS-01`). Never treated as universal without proof.
- **`[CONJECTURE]`**: Candidate universal mathematical statement surviving initial falsification attempts (e.g., `CONJ-01`).
- **`[FALSIFIED]`**: Candidate conjecture refuted with a concrete counterexample (e.g., `CONJ-XX` -> `FAIL-XX`).
- **`[INFORMAL-PROOF]`**: Complete mathematical proof written and checked by hand/symbolic computation, awaiting Lean 4 kernel verification.
- **`[LEAN-LEMMA]`**: Intermediate mathematical theorem compiled and kernel-checked in Lean 4 (`v4.35.0-rc4`) with zero `sorry` and `#print axioms` audited (e.g., `LEM-01`).
- **`[LEAN-MACHINE-THEOREM]`**: End-to-end Lean 4 theorem directly proved about the original 6-state, 2-symbol Turing machine `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` via an unbroken verified chain.

## Directory Contents

- [`problem.md`](./problem.md) — Exact Turing machine specification, upstream accelerated reductions (`State`, `PrevState`, `HighLevelState`), halting preimages, and mathematical formulation.
- [`literature.md`](./literature.md) — Survey of upstream `google-deepmind/cryptids`, `arXiv:2610.22603`, `busycoq`, and `bbchallenge` holdout lists.
- [`conjectures.md`](./conjectures.md) — Active and falsified conjectures with stable IDs (`CONJ-*`).
- [`results.md`](./results.md) — Established observations, informal theorems, and Lean-verified lemmas/theorems (`OBS-*`, `THM-*`, `LEM-*`).
- [`failed_approaches.md`](./failed_approaches.md) — Documented negative results, counterexamples, and structural obstructions (`FAIL-*`).
- [`verification.md`](./verification.md) — Toolchain versions, build commands, `#print axioms` audits, and `comparator` / `lean4checker` logs.
- [`next_steps.md`](./next_steps.md) — Prioritized queue of active mathematical directions and open obligations.
- [`sessions/`](./sessions/) — Chronological research logs.
