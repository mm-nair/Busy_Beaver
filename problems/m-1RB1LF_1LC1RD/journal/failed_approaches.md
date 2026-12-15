# Failed Approaches & Counterexamples — BB(6) Holdout #10

- **`FAIL-001`** `[FALSIFIED]`: "the four hub families H1–H4 of `OBS-003` are closed". Counterexample: H3 with `j = 2`, `m = 0` (prefix `[3,2,2,5,3]`) reaches prefix `[6,3,2,2,2,5,3]`. Prefixes nest without bound (e.g. `3 2^e 5 3 2^e 5 3 2^e 5 3`), so no finite set of Cert hubs with linear exponents can close the system. A proof needs either a regular invariant or induction over the prefix token list. Script: `experiments/shapebfs.py`.

- **`FAIL-002`** `[FALSIFIED]`: "natural tapes (runs ≥ 1, single-zero separators) are closed under macro steps". Counterexample: runs `[11,5,1,1,4,8]` reach `[3,2,20,0,3,2,2,4]` (a double zero). No halt occurs, so the safe class is larger than "natural".

- **`FAIL-003`** `[FALSIFIED]`: "runs ≡ 0 or 2 (mod 3) with `X ≡ 2` is a macro invariant". Counterexample: runs `[2,3,2,9]` with `X = 47` give an L-config containing a double zero.

- **`FAIL-004`** `[FALSIFIED]` (search exhausted, not a proof of nonexistence): small two-DFA CTL certificates. See `OBS-006` for the exact UNSAT sizes. The hybrid search with one side fixed to "last k bits (+ run length mod 3)" found nothing for free-side size 8–12 and k ≤ 10 (`experiments/sat/ctlfix.py`).

- **`FAIL-005`** `[FALSIFIED]`: hand-designed DFA families for a CTL. Each produced a spurious abstract path to the halting gate:
  - windows of the last k runs (+ forgotten-part class): leaks through guessed `000` gaps;
  - "natural beyond the window" classes: too strict, because real configurations contain `00` gaps;
  - "no `000` beyond distance h" + exact suffix bits: the abstraction invents short tapes whose right end has the wrong phase;
  - adding far-end run memory and half-tape length mod 3: still leaks at the right end of a left-to-right sweep.
  Lesson: the invariant needs the global phase relation between the converted region and the tape end.
