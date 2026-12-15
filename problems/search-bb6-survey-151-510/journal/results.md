# Results: BB(6) survey, indices 151..510

All raw-machine numbers come from the C++ simulators in `../experiments/` and were cross-checked against the Python reference `../experiments/tm.py` on the first events (same step counts at the extension events used below). Tags follow `AGENTS.md`.

## Survey

- **`OBS-S01`** `[OBSERVATION]`: 359 machines (indices 151..510 minus 369). No halt in 200,000 steps and none in 2^30 steps. Tape never exceeded 2^26 cells per side.
- **`OBS-S02`** `[OBSERVATION]`: Growth between t = 2^24 and t = 2^30 (exponent beta = log(ext(2^30)/ext(2^24))/log 64): log (beta < 0.12) 50 machines, beta in [0.12, 0.4) 35, [0.4, 0.6) 267, [0.6, 0.9) 5, >= 0.9 2. The 13 machines with beta near 1/3 include upstream problem S2 `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`. Full table in `../survey_screen.tsv`.
- **`OBS-S03`** `[OBSERVATION]`: 165 of 359 have no file under `upstream/cryptids/BusyBeaver/BB6/Accelerations`. 22 of those have log growth. The group with the smallest extents at 2^30 is `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` (176 cells; upstream StackReduction), `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB` (148; no upstream file), the `#167` family (136), and `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_*` (132 to 172; `WordRunReduction`).
- **`OBS-S04`** `[OBSERVATION]`: The `#167` family `1RB1LA_1LC1RD_1LA0LC_1RE0RB_*` has four members in this list (indices 166, 340, 440, 472; labels `#167`, `#344`, `#444`, `#477`). They share states A to D and differ in rows E and F.
- **`OBS-S05`** `[OBSERVATION]`: `bb6_mega_decider` with `--max-b 4 --ctl-max-leaves 512 --ctl-iters 100 --bbr-depth 40 --bbr-max-frontier 500000 --macro-steps 2000000` solves 0 of the 28 log-growth machines that have no upstream reduction in the first screen.
- **`OBS-S06`** `[OBSERVATION]`: Finite-automaton closure search (`../experiments/far_sat.py`, kissat 4.0.4). Encoding: DFA with `m` states over {0,1}, left word read forward, right word read backward with the same transition function, accepted triples `(q, s_L, s_R)`, closure under every transition (preimages quantified), halting rows forbidden. Any model is re-verified by a separate fixpoint (`verify`), so a certificate does not depend on the CNF. For all 359 machines `m = 2..6` is UNSAT within 20 s each. Larger sizes: `OBS-S07`.

- **`OBS-S07`** `[OBSERVATION]`: Larger DFA sizes, partial. `m = 7` is UNSAT for 8 of the 22 log-growth machines without upstream reduction (3.6 s to 25 s each) and `m = 8` is UNSAT for `#167` (185 s) and `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` (26 s). `#167` with `m = 9, 11, 13, 15` ran about 25 minutes each without answer and was stopped. The rest of the sweep was stopped for time. No certificate was found.

## `#167` `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`

Transition table (state: on 0 / on 1): A: 1RB / 1LA, B: 1LC / 1RD, C: 1LA / 0LC, D: 1RE / 0RB, E: 1RB / 0RF, F: 0RB / halt.

- **`OBS-167-01`** `[OBSERVATION]`: No halt in 1.2×10^10 raw steps (`extension_events.cpp`, 65 s). Tape extent 231 at the end. The left edge moves only at t = 3, 4, 21, 76, 1275, 4,071,934, 8,593,882,857 (positions -1 to -7).
- **`OBS-167-02`** `[OBSERVATION]`: Extension events are the steps where the head enters a new maximum cell in state D (then E, then B). Event times for event index 13..24: 2444, 3465, 5510, 9619, 17804, 34181, 66942, 132471, 263540, 525681, 1049966, 2098539. At each one the tape is `W 1^T` and `T` grows by exactly 3 per event (16, 19, ..., 49). `W` is `1^2 0 1^a2 0 ... 1^an 0` with every block after the first of odd length.
- **`OBS-167-03`** `[OBSERVATION]`: Counter increment. Let `Inc(W)` be the word `W'` produced by starting the machine in state D just right of `W 1^13` and running to the next extension event (505 to 541 steps, tail `1^16` afterwards). Then (`counter_checks.py 9000`, `counter_ranks.py 9000 13`):
  - from the event 13 word `[2,1,1,1,1,9,1,7,5,1]`, `Inc` gives a regular orbit of 7949 words ending in the single block word `[30,5,1]`;
  - along that orbit the block list is strictly increasing in lexicographic order, every block after the first is odd, the suffix `5,1` is fixed and the width `sum(b + 1)` is constant (39);
  - the next increment after `[30,5,1]` leaves this form (it builds `[2,1,...,1,9,1,1,1,5,3]` with a tail of length 1 when the synthetic tail 13 is used).
- **`OBS-167-04`** `[OBSERVATION]`: Round law. For the event 20 word and `j = 0..6`, the run from `W 1^(13+3j)` to the next extension event takes 509, 1017, 2041, 4089, 8205, 16393, 32773 steps and its result equals `Inc` applied `2^j` times to `W`. Moreover the real events 13..24 are exactly the orbit words of rank 0, 2, 6, 14, ..., 4094 (rank at event e is `2^(e-12) - 2`), so the real run up to t = 2,098,539 is the iterated counter.
- **`OBS-167-05`** `[OBSERVATION]`: Overflow 1. Event 24 is at rank 4094 with tail 49, so the next round (4096 increments) crosses the orbit end at rank 7948: the overflow happens 3854 increments into that round, at about t = 2,098,539 + 3854×512 ≈ 4.07×10^6. The first extension event after it (index 25, t = 4,073,104) has tail 31 and `W = [2, 1×15, 9, 1, 7, 1, 5]` of width 61. The tail counter was cut mid-round and its content became part of `W`.
- **`OBS-167-06`** `[OBSERVATION]`: Epoch 1. With synthetic tail 13, `Inc` from the event 25 word stays regular for at least 30000 increments (lexicographically increasing, odd blocks). The fixed suffix is now `7,1,5`. Epoch 1 lasts about 2^33 steps: the second left-edge move is at t = 8,593,882,857 and the extension gaps after it restart at about 2^18 (8,594,145,583 - 8,593,883,364 = 262,219). Epoch 0 ends near 2^22 steps and epoch 1 near 2^33 steps.
- **`OBS-167-07`** `[OBSERVATION]`: Halting condition on the raw machine. F is entered only from E reading 1, E only from D reading 0, so a halt needs D on a 0 that is the last cell of its zero run (run length 1) followed by a run of at least two ones. Over the first 6×10^8 steps the head was in state D on a 0 about 3.75×10^7 times. Zero-run lengths seen are 1 (6 times), 2, 4, 5 and 6 or more; the following run of ones always has length exactly 1 (or the tape end). So the halting pattern never occurs.
- **`OBS-167-08`** `[OBSERVATION]`: The run-length-modulus DFAs with `a, b` in 1..12 (states `(last symbol, run length mod a or mod b)`) are not closed for `#167` (`experiments/runmod_dfa.py`).

## Open

- No proof for any machine. The missing piece for `#167` is the epoch-to-epoch law: how the exhausted counter word and the tail `1^T` turn into the next epoch's wall and counter, and why that never produces the halting pattern of `OBS-167-08`.

## Epoch 2 layout (`#167`)

- **`OBS-167-09`** `[OBSERVATION]`: The first extension event after overflow 2 (t = 8,594,145,583, extent 153) has block list `[2, 1^25, 5,3,1,3,7,5,15,5,1,3, 1^22, 3, 1]`, where `1^k` means k consecutive blocks of length 1 (read from `ext167_12e9.txt`, produced by `extension_events.cpp`). The prefix `5,3,1,3,7,5,15,5,1,3` contains the last counter word of epoch 1 as a frozen block. From then on, each extension event (t = 8,594,145,608, ...,  8,594,669,741) removes one unit block from the `1^22` run and grows the last two blocks by 2 and 3 (`[5,4]`, `[7,7]`, `[9,10]`, `[11,13]`, ..., `[31,43]`). The extension gaps double each time (2^18, 2^19, ...). So the structure is a stack: the last word of each epoch is frozen below a longer wall and a new counter.
