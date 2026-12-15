# Failed Approaches & Obstructions — `m-1RB0LB_1RC0LA_1LB0RD`

## `FAIL-001`: Local / Finite-Depth Stack Invariant (`[FALSIFIED]`)

- **Hypothesis**: Every clean `5`-separated stack `W | [a_0, ..., a_{m-1}]` reflects safely off `<B` without halting or breaking `W`, regardless of how adjacent layers drain.
- **Refutation (`OBS-006`, `OBS-007`)**:
  - `W | [30, 2, 1, 15] <B` **halts** on `F1` in the raw TM.
  - `W | [30, 7, 3, 15] <B` **breaks the left wall `W`** in the raw TM.
- **Lesson**: Any valid non-halting proof must track global coupling between adjacent counter values (preventing simultaneous drain `a_i ~ 3 * a_{i+1}` across arbitrary depths `m`), not merely syntactic well-formedness of the stack.

## `FAIL-002`: Small Finite-State CTL / Fixed-Arity Reduction (`[OBSERVATION]`)

- **Obstruction**: Both `#318` and `#140` undergo unbounded recursive pump promotion (`m = 3 -> 5 -> 7 -> ... -> 136+`). Because the tape language contains arbitrarily many nested `011111`-separated counters whose ratios interact during drains, neither fixed-arity counter reductions nor small regular CTL languages capture the global invariant.
