# Holdout #183 — problem definition

[OBSERVATION] The supplied target is `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`, identified by the mission as zero-indexed entry 183 (line 184) of `BB6_holdouts_515.txt`. This preparation checks the exact supplied machine string; it does not independently authenticate that external dataset's numbering or snapshot date.

[OBSERVATION] The original scaffold recorded a different machine in an earlier registry naming example. That placeholder does not define this branch's scope. Every simulator and Hamiltonian in this directory uses the exact string above.

[OBSERVATION] Parsing the supplied string gives the following transition table; the raw simulator checks it against its independent explicit table before execution.

| State | Read 0 | Read 1 |
|---|---|---|
| A | 1 R B | 0 L E |
| B | 1 R C | 1 R B |
| C | 1 R D | 0 R A |
| D | 0 R E | HALT |
| E | 1 L F | 1 L A |
| F | 1 L A | 1 L F |

[OBSERVATION] D1 is the only halting transition. [INFORMAL-PROOF] After starting in blank A0, entry to D must come from C0, and entry to C must come from B0. A halt therefore has a preceding B visit that reads the word `001` ahead of its head, before B0 and C0 overwrite those two zeros with ones.

[CONJECTURE] The original blank-tape machine never halts. It remains unresolved, with no end-to-end Lean machine theorem in this library.

[OBSERVATION] The immediate mission prepares a reproducible local IBM Heron QAOA benchmark of a finite CTL/CEGAR cut instance. The finite graph over-approximates the machine and can contain phantom paths. Recovering its known min-cut is not a proof of non-halting, a halt witness, or a demonstration of quantum advantage. Human approval of a later live benchmark is outside this goal's zero-submission authorization.
