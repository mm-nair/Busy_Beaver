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
- **`FAIL-004`** (`experiments/crossings.c`, `crossmax.c`, `crossmax000.c`): bounded crossing sequences (Hennie) over the hub family `A>0 1 0 W`. Hill-climbing over `W` drives the crossings per boundary in one bounce to 46. Restricting to `W` without `000`, which contains every junk shape found, still reaches 62. The large counts come from prefixes such as `(011)^n` that start a second bouncer regime made of `(100)^k` blocks inside one bounce. A crossing-sequence certificate would need a much smaller regular language of reachable `W`, and no such language has been found to be closed.
- **`FAIL-005`** (`experiments/mse/mse.py`): a prototype symbolic closed-set search, with counted blocks in the middle, an arbitrary right tail and a blank left side, plus widening of repeated literals. It exceeds 300,000 shapes without closing, because reading arbitrary junk cell by cell branches exponentially. Widening coarse enough to stop that discards what the return pass reads back.
- **`FAIL-006`** (`experiments/junksys/gooddfa.py`, `g2test.py`, `g3test.py`, `experiments/nest/stackcross.c`): the junk family "every deep S level has `m ≥ 5`" is not closed under the over-approximated hub dynamics (any residue at any time). A level X with run 0 that serves as the turnaround level borrows one pair from the following level: `(X=(m,0), (m',j')) → ((6, 2m+5), (m'−1, j'))`. By tuning residues with strips, the front run can be brought back to 0 again and again, so a deep S level can be decremented to `m ≤ 1`.
  - The refinements "small S only at level 2" and "no two adjacent small S" are also not closed (borrows happen after X at any depth, and strips decrement a `(5,2)` front).
  - Long stacks of `(1,2)` or `(2,2)` levels run a nested bouncer inside the junk. Crossings grow roughly linearly with stack height even with `x = 3000`; for example 176 crossings at height 400. So such stacks do not fit the bounded-pass transducer.
  - Open question: are such stacks reachable in the over-approximation? Adversarial and greedy searches (`sseek*.c`) never produced a deep S level with `m < 5` from empty junk.
