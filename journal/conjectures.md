# Conjectures and Epistemic Status

All conjectures are tracked with stable IDs and explicit epistemic tags (`[CONJECTURE]`, `[FALSIFIED]`, `[INFORMAL-PROOF]`, `[LEAN-LEMMA]`, `[LEAN-MACHINE-THEOREM]`).

---

## Promoted to Proven Theorems (Formalizing in Lean 4)

- **`CONJ-001` $\to$ `THM-PARITY-A`** (`[INFORMAL-PROOF]`, formalizing in `Holdout623`):
  Every state `.D a d` reachable from `.D 0 7` under `highLevelNext` satisfies `a % 2 = 0`. Consequently, Halt Type I (`B5`) is completely unreachable.
- **`CONJ-002` $\to$ `THM-DRAINB-SHIELD`** (`[INFORMAL-PROOF]`, formalizing in `Holdout623`):
  For all $a_0, b_0, d_0 \in \mathbb{N}$ with $a_0 \equiv b_0 \pmod 2$, if $2b_0 - 1 < 7 \cdot 3^{a_0}$ (equivalently $2b_0 \le 7 \cdot 3^{a_0}$), then $\mathrm{drainB}(a_0, b_0, d_0) \ne \mathrm{none}$. Sharp at $b_0 = (7 \cdot 3^{a_0} + 1)/2$ for every $a_0 \ge 0$.
- **`CONJ-003` $\to$ `THM-MASS-CONSERVATION` & `THM-STRICT-LYAPUNOV`** (`[INFORMAL-PROOF]`, formalizing in `Holdout623`):
  $\Phi(a,b,d) = 2a + 3b + d$ increases by $2 - \mathbf{1}_{[a < s]} \in \{1, 2\}$ on every `drainB` step; hence $2a' + d' \ge 2a + d + 5$ across every `highLevelNext` transition.

---

## Falsified Conjectures

- **`CONJ-004` (`[FALSIFIED]` — Modular Residue Invariant Beyond `a % 2 = 0`)**:
  *Statement*: There exists a modulus $M \ge 2$ such that the forward orbit of `.D 0 7` omits at least one residue pair $(a \bmod M, d \bmod M)$ with $a$ even, thereby separating `.D 0 7` from halting configurations.
  *Counterexample*: Exhaustive check on steps $5..5000$ of the orbit of `.D 0 7` visits **100% of all even-$a$ residue pairs** for every tested modulus $M \in \{2,3,4,5,6,7,8,9,10,12,16,18,24,27,32,36\}$ (e.g. $729/729$ mod 27, $512/512$ mod 32, $648/648$ mod 36).
- **`CONJ-005` (`[FALSIFIED]` — Garden-of-Eden Obstruction on Even-$a$ Halting States)**:
  *Statement*: Every even-$a$ configuration `.D a d` with `highLevelNext (.D a d) = none` has empty backward preimage (or bounded backward tree depth $\le k_0$ for small $k_0$) in even-$a$ space.
  *Counterexample*: Even on the 1-parameter start slice `.D 0 d₀`, halting trajectories of substantial depth exist: `.D 0 12` (2 steps), `.D 0 73` (6 steps, note $73 \equiv 7 \pmod 6$), `.D 0 8` (14 steps), `.D 0 251` (28 steps), `.D 0 345` (30 steps).
- **`CONJ-006` (`[FALSIFIED]` — Uniform Positive Lower Bound on $|a - d| / (a + d)$)**:
  *Statement*: Along the orbit of `.D 0 7`, $|a - d| / (a + d)$ is bounded away from $0$ by a positive constant $\delta > 0$.
  *Counterexample*: In 20,000 steps, $|a - d| / (a + d) < 0.002$ occurs 34 times (matching uniform heuristic density), reaching $2.09 \times 10^{-5}$ at step 6900 (`|a-d|` has 2103 bits vs `a+d` 2119 bits).

---

## Active Open Conjectures

- **`CONJ-007` (`[CONJECTURE]` — Non-Halting of #623)**:
  `IsDoesNotHalt target`, equivalently `¬ CollatzHalts highLevelNext (.D 0 7)`.
  *Evidence*: Exact accelerated trajectory verified non-halting through $> 20,000$ high-level steps ($a + d \approx 2^{6137} \approx 10^{1847}$, far beyond upstream's $1.5 \times 10^{72}$ horizon); heuristic remaining Borel–Cantelli hazard $\ll 10^{-1800}$.
- **`CONJ-008` (`[CONJECTURE]` — Strict Positivity $a_t \ge 2$ and $B_2, B_6$ Unreachability for $t \ge 1$ on `.D 0 7`)**:
  For every $t \ge 1$ along the orbit of `.D 0 7`, $a_t \ge 2$, $a_t \ne d_t + 2$, and no underflow occurs for $t \ge 9$.
  *Warning*: Likely just as hard to prove unconditionally as `CONJ-007` itself, because `a_t = 0` or `a_t = d_t + 2` corresponds to the same logarithmic near-collision corridor $|a - d| \le O(\log(a+d))$ as Halt Type II.
- **`CONJ-009` (`[CONJECTURE]` — Joint Base-3 / Base-2 Regular or Context-Free Obstruction)**:
  Investigate whether synchronous base-3 or base-6 representations of $(a, d)$ (or $(2a + d, d)$) satisfy an automata-theoretic invariant, or whether mixing destroys all finite-automaton invariants in every base $B$. (Must be tested directly!)
