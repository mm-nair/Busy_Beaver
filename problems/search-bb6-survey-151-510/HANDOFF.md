# Handoff: BB(6) survey, indices 151..510

> Follow [`../../AGENTS.md`](../../AGENTS.md) and [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md). This directory has no `problem.env` and no Lean library, so `verify_all.sh` ignores it.

## 1. Current status

- Survey done for 359 machines (`survey_screen.tsv`). No machine resolved.
- Best candidate: index 166, label `#167`, `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`. Its twins in the list: `#344` (`..._1RB0RF_1RC---`), `#444`, `#477` (different E and F rows, not checked).
- Verified by computation only (`[OBSERVATION]`): see `journal/results.md` `OBS-167-01` to `OBS-167-08`.

## 2. What is established for `#167`

1. Real run up to t = 2,098,539 equals an iterated counter: the word `W` left of the tail `1^T` advances by `Inc^(2^j)` in a round with tail `T = 13 + 3j`.
2. `Inc` is the lexicographic successor on a restricted set of block lists (all blocks odd except the first, fixed suffix `5,1`, constant width 39). 7949 states in epoch 0.
3. Overflow 1 at t about 4.07×10^6 turns the exhausted word plus the half-consumed tail counter into a wider word (width 61, suffix `7,1,5`), still an `Inc` counter for at least 30000 increments. Overflow 2 near 2^33.
4. Halting needs a D-on-0 visit with zero run length 1 and at least two ones after it. It did not occur in 6×10^8 steps.

## 3. What is missing for a proof

- The epoch law: from the last word of epoch `e` and the tail counter value at overflow, the first word and suffix of epoch `e+1`, and the number of increments of epoch `e+1`. Only epochs 0 and 1 are observable by raw simulation (epoch 2 starts at 8.594×10^9 steps; its length is far beyond raw simulation).
- A rank/unrank description of the restricted lexicographic order (to compute epoch capacities without iterating).
- A proof that the halting pattern cannot arise inside `Inc` (a finite check over the words, but the words are unbounded in epoch `e`) nor at an overflow.
- Lean: nothing yet. A plan: prove raw-machine lemmas for the tail `1^(13+3j)` round by induction on `j` (the same style as `formal/AccelDeepSearch/SobcTick.lean`), then the `Inc` rewriting lemmas for arbitrary words in the language.

## 4. Failed approaches

See `journal/failed_approaches.md`. SAT-based finite-automaton closure certificates for `#167` with 9, 11, 13, 15 states ran about 25 minutes each without result and were stopped (the 3000 s limit was not reached); 2 to 6 states is UNSAT for all 359 machines.

## 5. Next steps

1. Write a C++ counter-level simulator for `#167`: state `(W, tail counter)`, with `Inc^n` by lexicographic rank arithmetic, cross-checked against `extension_events.cpp` at events 13..24 and at the two overflows. Use it to read off epoch 2 and 3 and guess the epoch law.
2. Run the same tail-probe method (`counter_rounds.py` style) on `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` and `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB` (the next smallest log-growth machines).
3. Larger FAR sizes (m = 10 to 20) with DFA symmetry breaking (BFS state order) for the 22 log-growth machines without upstream reduction.
