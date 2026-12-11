# Failed Approaches — BB(6) Holdout Junk-Stack Bouncer

- **`FAIL-001`**: Two-DFA CTL certificates found by SAT (`experiments/farsat.py`, `farsat2.py` with BFS symmetry breaking, kissat): UNSAT for every left/right size up to 11×11, and for 6×12, 12×6 and 8×16.
- **`FAIL-002`**: Hand-built DFA families with the forward-closure check (`experiments/ctlclose.py`, `skel.py`) all reach the halting tuple:
  - k-cell windows (k ≤ 10);
  - windows times a `(10)*` or "no `11`" monitor;
  - delayed monitors;
  - allowed-k-gram automata (k ≤ 8), with and without monotone flags;
  - the exact left language `(10)*(ε|1|0)` with a "no `00`" right DFA.

  The failures come from popping ambiguity on the right half.
- **`FAIL-003`** (`experiments/enumpds2.c`, `pdsR.py`): with one half-tape kept exact as a pushdown stack, so that post* gives the best possible regular set for that side, every DFA on the other side with at most 7 states still reaches the halting tuple. This holds in both orientations, over 23.8 million canonical DFAs each. The same enumerator finds the known 2-state certificate of `1RB0RC_1LC1RD_1RA1LE_1LA0RD_0LE1RF_1LB---`. So any two-DFA CTL certificate for this machine needs more than 7 states on each side.
