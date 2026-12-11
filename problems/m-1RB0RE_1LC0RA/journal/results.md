# Results — BB(6) Holdout Junk-Stack Bouncer

Machine `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`: line 431 of the 515-holdout list, with no upstream acceleration.

- **`OBS-001`** `[OBSERVATION]` (`experiments/recsnap.c`): from the blank tape, the machine settles into cycles that start at `D(Z, J) = 0^∞ A>0 1 0 1^Z J`.
  - Inside a cycle, the head bounces over a `(10)^x` region at the left end. Each sweep turns `A>0 (10)^x 1^y` into `A>0 (10)^(x+5) 1^(y-3)`.
  - When `1^y` runs out, a reset rebuilds `1^(Z')` with `Z'` about `10 Z / 3`.
- **`OBS-002`** `[OBSERVATION]` (`experiments/reset431.py`): with nothing to the right (cycle start `A>0 (10)^6 1^Y`), the reset map is:
  - `Y ≡ 0 (mod 3)`: `Y' = (10Y + 36)/3`;
  - `Y ≡ 1 (mod 3)`: `Y' = (10Y + 32)/3`;
  - `Y ≡ 2 (mod 3)`: `Y' = (10Y - 26)/3`, leaving the word `(01)^7 1^3` to the right.

  From blank the orbit is `52, 184, 624, 2092, 6984, ...`. With leftover words present, the cycle map stays affine with slope `10/3` and depends on the word's first runs.
- **`OBS-003`** `[OBSERVATION]` (`experiments/halts431.c`, `rand431.c`, `struct431.c`): one cycle from `D(Z, J)` always ends at another `D(Z', J')` without halting. This held in:
  - every case with `J` up to 12 bits and `Y ≤ 30`;
  - 20,000 cases with random `J` up to 400 bits and `Y < 300`;
  - 200,000 cases with `J` built from blocks such as `(01)^m` and `1^k`.

  The head enters `J` only during the reset. It goes deep only by absorbing runs of `1` and alternating `01` stretches. This suggests a closed tape language with an unconstrained right side, which gives `CONJ-001`.
- **`OBS-004`** `[OBSERVATION]` (`experiments/inv431.c`, `inv00.c`, `near431.c`): from blank, checked at every step:
  - The half-tape left of the head never contains `11` (3×10^9 steps).
  - The half-tape right of the head never contains `00` before its last `1` (3×10^6 steps).
  - When C reads 0, the cells 2 and 3 to its left are 0. When F reads 0, the 3 cells to its left are `010` or `000`.

  The machine halts only when C or F reads 0 with `111` to its left, so the first invariant alone rules out halting. It is inductive as long as A never reads 0 with a 1 to its left: A on 0 is the only rightward move that writes a 1.
- **`OBS-005`** `[OBSERVATION]` (`experiments/ngrams.c`): over the first 2×10^8 steps:
  - the 3-grams of the left half (after its first 1) are only `010`, `100`, `101`, so the left half lies in `(10)* (ε | 1 | 0)`;
  - the right half avoids `00`, `0110`, `1110`, `1100`.
- **`OBS-006`** `[OBSERVATION]` (`experiments/perturb.py`): changing the length of a `(10)`, `(01)` or `1` run by ±1 to ±3, in 2,692 configurations taken from the real run, never caused a halt within 3×10^5 steps. Non-halting does not depend on exact counts, which is consistent with a regular (CTL) invariant.
- **`OBS-007`** `[OBSERVATION]` (`experiments/resettrace.py`, `hubrules.c`): the junk is not a separate object. The bouncer `A>0 (10)^x w` reads the word `w` to its right from the left:
  - each sweep eats three `1`s, so `1^(y+3) t` becomes `(10)^(x+5)`-type progress over `1^y t`;
  - when the leading `1`-run is shorter than 3, it keeps eating into the following `(01)` pairs;
  - a reset happens when the next symbols form a stop pattern. The reset turns `(10)^x` into a `1`-run of length about `2x` and rewrites a short prefix of the rest.

  So one hub family `H(x, y, t) = 0^∞ A>0 (10)^x 1^y t`, with `t` an arbitrary right tail, should cover every reachable cycle. The proof then needs one sweep lemma, `H(x, y+3, t) ⟶ H(x+5, y, t)`, and a finite table of cases for `y < 3` split on a short prefix of `t`. Runs of `(01)` in that prefix need symbolic chain lemmas. This plan replaces the CTL route (`FAIL-001` to `FAIL-003`).
