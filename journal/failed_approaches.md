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
