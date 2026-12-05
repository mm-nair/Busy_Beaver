# Failed Approaches & Counterexamples

Documenting failed approaches and concrete counterexamples prevents circular exploration and clarifies why #623 resists standard Busy Beaver deciders.

---

## `FAIL-001`: Pure Modular / Congruence Invariants on $(a, d)$
- **Hypothesis (`CONJ-004`)**: Since parity `a % 2 = 0` eliminates Halt Type I, perhaps a finer congruence mod $M = 2^u 3^v$ on $(a, d)$ (or linear combinations such as $2a + d$, $a - d$) avoids the residue classes of Halt Type II (e.g., `.D 4 2` has $a \equiv 4, d \equiv 2 \pmod 6$).
- **Experiment**: Computed `(a mod M, d mod M)` over steps $5..5000$ of `.D 0 7` for $M \in \{2,3,4,5,6,7,8,9,10,12,16,18,24,27,32,36\}$.
- **Outcome**: **100% of all even-$a$ residue pairs** are visited for every tested modulus $M$.
- **Mathematical Explanation**: Away from underflow, $d' = d_0 + 3b_0 + \psi(b_0)$ where $\psi(b_0)$ depends on the full base-3 digit expansion of $b_0$ (sum of $2s_j + 4\cdot\mathbf{1}_{[u_j\equiv 1]}$ across arbitrarily high ternary digits). High-order base-3 digits of $b_0$ feed directly into low-order residues of $a'$ and $d'$ modulo any integer $M$, destroying purely periodic mod-$M$ structure except `a % 2 = 0` (which survives because every step changes $a + b$ by $0 \pmod 2$ regardless of ternary digits!).

---

## `FAIL-002`: Finite Backward-Preimage / Garden-of-Eden Closure on $\mathcal{H}_1$
- **Hypothesis (`CONJ-005`)**: Perhaps even-$a$ 1-step halting configurations (like `.D 4 2`, `.D 6 1`, `.D 10 10`) have empty preimages or die out within $k \le 5$ backward steps under `highLevelNext`.
- **Experiment**: Forward/backward reachability scan on $[0, 200]^2$ and `[0] × [0..500]`.
- **Outcome**: Falsified. Starting even from $a_0 = 0$:
  - `.D 0 12` and `.D 0 17` halt in 2 steps;
  - `.D 0 73` (note $73 \equiv 7 \pmod 6$!) halts in 6 steps;
  - `.D 0 8` and `.D 0 168` halt in 14 steps;
  - `.D 0 251` halts in 28 steps;
  - `.D 0 345` halts in 30 steps.
- **Mathematical Explanation**: For $a' \ge 2$, `highLevelNext` has asymptotic Jacobian determinant $\pm 3$ on each half-cone ($a > d$ and $a \le d$), so roughly $\sim 1/2$ of states have $\ge 1$ predecessor (and $\sim 20\%$ of those have 2 predecessors, creating branching backward trees that survive indefinitely along sparse preimage branches).

---

## `FAIL-003`: Constant Ratio Gap $|a - d| \ge \delta (a + d)$
- **Hypothesis (`CONJ-006`)**: Because no underflow ($a < s$) occurs in steps $9..20000$ of `.D 0 7`, maybe $|a - d| / (a + d)$ stays bounded away from $0$.
- **Experiment**: Tracked $\min |a - d| / (a + d)$ over 20,000 high-level steps (`task-103`).
- **Outcome**: Falsified. $|a - d| / (a + d) < 0.002$ occurred 34 times in 20,000 steps (consistent with near-uniform ergodic density near $a = d$), reaching $2.09 \times 10^{-5}$ at step 6900.
- **Mathematical Explanation**: Absence of halting/underflow after step 8 is explained heuristically by Borel–Cantelli: the target corridor width grows only logarithmically ($\sim \log_3(a+d) \propto t$) while $a + d$ grows exponentially ($\sim 2^{0.307 t}$), so a uniform-like ratio hits the corridor with probability $O(t \cdot 2^{-0.307 t})$ at step $t$. Any genuine proof cannot rely on a linear cone exclusion $|a - d| \ge \delta (a + d)$.

---

## `FAIL-004`: Synchronous Base-2 / Base-3 / Base-6 Digit-Automaton Invariants
- **Hypothesis (`CONJ-009`)**: Since `drainB` reads $2b - 1$ in base $3$ while $x \mapsto (2x - d)$ subtracts in base $2$, perhaps synchronous least-significant-digit (or base-6) pairs of $(x_t, d_t)$ along the orbit of `evenStart = .D 0 7` avoid some finite-automaton state needed to reach $\mathcal{H}_1$.
- **Experiment**: `experiments/gauss_diophantine_probe.py` simulated $18,000$ exact `evenNext` steps (reaching $5,521$-bit integers $\approx 10^{1661}$) and recorded synchronous LSB digit pairs:
  - 4-bit synchronous base-2 pairs $(x_t \bmod 16,\ d_t \bmod 16)$: **$256 / 256$ ($100.0\%$) visited**.
  - 3-trit synchronous base-3 pairs $(x_t \bmod 27,\ d_t \bmod 27)$: **$729 / 729$ ($100.0\%$) visited**.
  - 2-digit synchronous base-6 pairs $(x_t \bmod 36,\ d_t \bmod 36)$: **$1286 / 1296$ ($99.2\%$) visited** (the remaining 10 rare pairs having expected waiting time comparable to $18,000$).
- **Mathematical Explanation**: By `THM-SKEW-LINEAR-DECOMPOSITION` (`Transducer.lean`), away from underflow $d' = d_0 + 3b_0 + 2L(b_0)$ where $L(b_0)$ sums digit-dependent weights over the *entire* ternary expansion of $b_0$. Every turnaround feeds $2x - d$ into $a_0$ and $2x$ into $b_0$, shearing base-2 carries against base-3 carries and injecting arbitrary high-order ternary digits into the low-order digits of $(x', d')$. Thus no synchronous regular-language / finite-automaton invariant on $(x, d)$ in base $2$, $3$, or $6$ separates `evenStart` from $\mathcal{H}_1$.

---

## `FAIL-005`: Algebraic / Polynomial Invariants on $(x, d)$
- **Hypothesis**: Perhaps $(x_t, d_t)$ lies on or stays on one side of a non-trivial polynomial curve $P(x, d) = 0$ separating the orbit from $\mathcal{H}_1$.
- **Experiment & Obstruction**: Over $18,000$ steps (`experiments/gauss_diophantine_probe.py`), the normalized projective coordinate $u_t = d_t / (4x_t + d_t)$ at cascade turnarounds matches the continuous **Gauss continued-fraction density** $\rho(u) = \frac{1}{(1+u)\ln 2}$ across all ten decile bins $[0, 0.1), \dots, [0.9, 1.0)$ within $\pm 0.0032$, and empirical growth `0.306722` bits/step matches the analytic Gauss integral $\frac{1}{\ln 2}\int_0^1 \frac{\ln(1+2u)}{1+u}\,du \approx 0.306425$. Because $4x_t + d_t \to \infty$ while $u_t$ is dense in $(0, 1)$, the Zariski closure of the orbit in $\mathbb{A}^2$ is all of $\mathbb{A}^2$ (no non-zero polynomial vanishes on the infinite tail, and any homogeneous polynomial cone omits an open interval of $u \in (0, 1)$, which the Gauss renormalization visits infinitely often).
