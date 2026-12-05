# Conjectures and Epistemic Status

All conjectures are tracked with stable IDs and explicit epistemic tags (`[CONJECTURE]`, `[FALSIFIED]`, `[INFORMAL-PROOF]`, `[LEAN-LEMMA]`, `[LEAN-MACHINE-THEOREM]`).

---

## Promoted to Lean-Verified Theorems (`formal/Holdout623/`)

- **`CONJ-001` $\to$ `THM-PARITY-A` & `THM-EVEN-REDUCTION`** (`[LEAN-MACHINE-THEOREM]`, `StateInvariant.lean` & `Parity.lean`):
  Every state `.D a d` reachable from `.D 0 7` under `highLevelNext` satisfies `a % 2 = 0` (`highLevel_reachable_a_even`), and at the 6-family `State` level every reachable `H` has odd `a_H` (`reachable_H_odd`). Consequently, Halt Type I (`B5`) is completely unreachable (`isDoesNotHalt_iff_even_acceleration`).
- **`CONJ-002` $\to$ `THM-DRAINB-SHIELD` & `THM-HALT1-CORRIDOR`** (`[LEAN-LEMMA]`, `Shield.lean`):
  For all $a_0, b_0, d_0 \in \mathbb{N}$ with $a_0 \equiv b_0 \pmod 2$, if $2b_0 \le 7 \cdot 3^{a_0}$, then $\mathrm{drainB}(a_0, b_0, d_0) \ne \mathrm{none}$ (`drainB_ne_none_of_shield`), confining 1-step halts to a narrow logarithmic diagonal strip (`highLevelNext_eq_none_corridor`). Furthermore, for $2b_0 \le 3^{a_0 + 1}$, *zero* underflows occur and `drainB` shifts $a$ affinely (`drainB_shift_a`, `Transducer.lean`).
- **`CONJ-003` $\to$ `THM-STRICT-LYAPUNOV` & `THM-ANCESTOR-DEPTH-BOUND`** (`[LEAN-LEMMA]`, `Lyapunov.lean` & `Cascade.lean`):
  $2a' + d' \ge 2a + d + 5$ across every `highLevelNext` / `evenNext` transition (`highLevelNext_mass_strict_mono`, `evenNext_mass_strict_mono`), implying universal acyclicity (`highLevelNext_acyclic`) and finite backward ancestor trees (`evenNext_reachesIn_mass_bound`).

---

## Falsified Conjectures

- **`CONJ-004` (`[FALSIFIED]` $\to$ `FAIL-001` — Modular Residue Invariant Beyond `a % 2 = 0`)**:
  *Statement*: There exists $M \ge 2$ such that the forward orbit of `.D 0 7` omits at least one even-$a$ residue pair $(a \bmod M, d \bmod M)$.
  *Counterexample*: Steps $5..5000$ visit **100% of all even-$a$ residue pairs** for every tested modulus $M \in \{2,3,4,5,6,7,8,9,10,12,16,18,24,27,32,36\}$.
- **`CONJ-005` (`[FALSIFIED]` $\to$ `FAIL-002` — Universal Bounded-Depth Backward Extinction on $\mathcal{H}_1$)**:
  *Statement*: Every even-$a$ halting configuration has backward preimage depth $\le k_0$ for small uniform $k_0$.
  *Counterexample*: While all 24 halting states below mass $100$ terminate at backward depth $\le 4$ (`exact_backward_basin_le_100`), deeper halting paths exist at higher mass even from $x_0 = 0$: `.D 0 12` (2 steps), `.D 0 73` (6 steps, $73 \equiv 7 \pmod 6$), `.D 0 8` (14 steps), `.D 0 251` (28 steps), `.D 0 345` (30 steps).
- **`CONJ-006` (`[FALSIFIED]` $\to$ `FAIL-003` — Uniform Linear Cone Gap $|2x - d| \ge \delta (4x + d)$)**:
  *Statement*: Along the orbit of `evenStart`, $|2x - d| / (4x + d)$ stays bounded away from $0$.
  *Counterexample*: Over $18,000$ exact steps (`experiments/gauss_diophantine_probe.py`), $|2x - d| / (4x + d)$ reaches $1.394 \times 10^{-5}$ at step $6901$ (`mass ~ 2^2119`), matching continuous Gauss density near $u = 1/3$.
- **`CONJ-009` (`[FALSIFIED]` $\to$ `FAIL-004` — Synchronous Base-2 / Base-3 / Base-6 Digit-Automaton Invariant)**:
  *Statement*: Synchronous LSB digit pairs of $(x_t, d_t)$ in base $2$, $3$, or $6$ omit a regular language separating `evenStart` from $\mathcal{H}_1$.
  *Counterexample*: Over $18,000$ exact steps, `256/256` ($100\%$) of 4-bit base-2 pairs, `729/729` ($100\%$) of 3-trit base-3 pairs, and `1286/1296` ($99.2\%$) of 2-digit base-6 pairs are visited.

---

## Active Open Conjectures

- **`CONJ-007` (`[CONJECTURE]` — Non-Halting of Holdouts #623 and #568)**:
  `IsDoesNotHalt target` (and equivalently `IsDoesNotHalt target568` by `isDoesNotHalt_568_iff_623`).
  *Evidence*: Kernel-verified past $1,100$ steps and mass $4x + d \ge 10^{100}$ (`no_halt_below_googol`), and simulated with exact compressed 3-adic arithmetic through $18,000$ `evenNext` steps reaching $5,521$-bit configurations ($4x + d \approx 10^{1661}$, $> 10^{1589}\times$ beyond upstream's $1.5 \times 10^{72}$ horizon); heuristic remaining Borel–Cantelli hazard $< 10^{-1650}$.
- **`CONJ-008` (`[CONJECTURE]` — Exact Underflow-Freeness Along the Orbit of `evenStart`)**:
  Every transition from `evenStart = .D 0 7` for all $t \ge 1$ operates strictly inside the skew-linear no-underflow regime $U = 0$ (and for $t \ge 10$, $\alpha_t \ge 75$, so $2b_t \ll 3^{\alpha_t + 1}$).
  *Evidence*: Verified on **100% of steps $1..18000$** (`U = 0` at every single step, minimum $\alpha_t = 21$ at step $9$ and $\alpha_t = 75$ at step $15$). Note: by `drainB_shift_a` (`Transducer.lean`), `CONJ-008` implies `CONJ-007` immediately!
- **`CONJ-010` (`[CONJECTURE]` — Gauss Renormalization Law & Exact Lyapunov Exponent)**:
  Along the orbit of `evenStart`, the normalized turnaround ratio $u_k = \frac{2x_{t_k}}{d_{t_k}} \in (0, 1)$ is equidistributed with respect to the Gauss invariant measure $d\mu(u) = \frac{du}{(1 + u)\ln 2}$, and the asymptotic bit-growth rate per `evenNext` step equals:
  $$\lim_{t \to \infty} \frac{\log_2(4x_t + d_t)}{t} = \frac{\displaystyle\int_0^1 \log_2\!\left(1 + \frac{2u}{1}\text{ cascade gain}\right) \frac{du}{(1+u)\ln 2}}{\displaystyle\int_0^1 \left(1 + \left\lfloor \frac{1}{2u}\right\rfloor\right)\frac{du}{(1+u)\ln 2}} \approx 0.306425\text{ bits/step}$$
  (matching the $18,000$-step empirical rate `0.306722` to within $3 \times 10^{-4}$).
- **`CONJ-011` (`[CONJECTURE]` — Effective Diophantine Gap at Turnarounds)**:
  Along the orbit of `evenStart`, $|2x_t - d_t| \ge \log_3(4x_t + d_t) + 6$ for all sufficiently large $t$ (analogous to Roth/Ridout-type irrationality bounds on the effective continued-fraction expansion generated by the era quotients $r_k$), which by `highLevelNext_eq_none_corridor` is sufficient for `IsDoesNotHalt target`.
