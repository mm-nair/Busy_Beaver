# Conjectures and Epistemic Status

All conjectures are tracked with stable IDs and explicit epistemic tags (`[CONJECTURE]`, `[FALSIFIED]`, `[INFORMAL-PROOF]`, `[LEAN-LEMMA]`, `[LEAN-MACHINE-THEOREM]`).

---

## Promoted to Lean-Verified Theorems (`formal/Holdout623/`)

- **`CONJ-001` $\to$ `THM-PARITY-A` & `THM-EVEN-REDUCTION`** (`[LEAN-MACHINE-THEOREM]`, `StateInvariant.lean` & `Parity.lean`):
  Every state `.D a d` reachable from `.D 0 7` under `highLevelNext` satisfies `a % 2 = 0` (`highLevel_reachable_a_even`), and at the 6-family `State` level every reachable `H` has odd `a_H` (`reachable_H_odd`). Consequently, Halt Type I (`B5`) is completely unreachable (`isDoesNotHalt_iff_even_acceleration`).
- **`CONJ-002` $\to$ `THM-DRAINB-SHIELD`, `THM-HALT1-CORRIDOR` & `THM-MINA-EXACT`** (`[LEAN-LEMMA]`, `Shield.lean`, `Transducer.lean` & `SingleLayer.lean`):
  For all $a_0, b_0, d_0 \in \mathbb{N}$ with $a_0 \equiv b_0 \pmod 2$, if $2b_0 \le 7 \cdot 3^{a_0}$, then $\mathrm{drainB}(a_0, b_0, d_0) \ne \mathrm{none}$ (`drainB_ne_none_of_shield`), confining 1-step halts to a narrow logarithmic diagonal strip (`highLevelNext_eq_none_corridor`). Moreover, `drainB_eq_of_ge_minA` (`SingleLayer.lean`) gives the exact threshold $a_0 \ge \mathrm{minA}(b_0)$ ($\le a_0$ whenever $2b_0 \le 3^{a_0+1}$, `minA_le_of_parity_pow3`) for zero-underflow skew-linear execution.
- **`CONJ-003` $\to$ `THM-STRICT-LYAPUNOV`, `THM-ANCESTOR-DEPTH-BOUND` & `THM-ERA-ACCELERATION`** (`[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`, `Lyapunov.lean`, `Cascade.lean` & `Era.lean`):
  $2a' + d' \ge 2a + d + 5$ across every `highLevelNext` / `evenNext` transition (`highLevelNext_mass_strict_mono`, `evenNext_mass_strict_mono`), implying universal acyclicity (`highLevelNext_acyclic`), finite backward ancestor trees (`evenNext_reachesIn_mass_bound`), and fuel-free termination of every cascade run (`evenNext_cascade_x_lt`, `is_valid_era_acceleration`).

---

## Falsified Conjectures & Proved Obstructions

- **`CONJ-004` (`[FALSIFIED]` $\to$ `FAIL-001` & `FAIL-006` — Modular / Profinite Residue Invariant Beyond `a % 2 = 0`)**:
  *Statement*: There exist moduli $M_1, M_2 \ge 1$ such that the zero-underflow transition map `evenNext` (or the forward orbit of `.D 0 7`) omits residue classes $(x' \bmod M_1, d' \bmod M_2)$ separating reachable states from halting configurations.
  *Refutation*: Empirically Steps $5..5000$ visit 100% of even-$a$ residue pairs for $M \le 36$; unconditionally in Lean 4, `evenNext_surjective_mod2D` (`Valuation.lean`) proves that zero-underflow cascade steps alone surject onto **every** $(r_1 \bmod M_1,\ r_2 \bmod M_2)$ congruence class for all $M_1, M_2 \ge 1$.
- **`CONJ-005` (`[FALSIFIED]` $\to$ `FAIL-002` — Universal Bounded-Depth Backward Extinction on $\mathcal{H}_1$)**:
  *Statement*: Every even-$a$ halting configuration has backward preimage depth $\le k_0$ for small uniform $k_0$.
  *Counterexample*: While all 24 halting states below mass $100$ terminate at backward depth $\le 4$ (`exact_backward_basin_le_100`) and infinitely many halting states are global Garden-of-Eden states (`infinite_garden_of_eden_halting_sequence`), deeper halting paths exist even from $x_0 = 0$: `.D 0 1` in `EvenState` (2 steps, `evenNext_halt_two_steps_witness`), and in `HighLevelState` `.D 0 12` (2 steps), `.D 0 73` (6 steps), `.D 0 8` (14 steps), `.D 0 251` (28 steps), `.D 0 345` (30 steps).
- **`CONJ-006` (`[FALSIFIED]` $\to$ `FAIL-003` — Uniform Linear Cone Gap $|2x - d| \ge \delta (4x + d)$)**:
  *Statement*: Along the orbit of `evenStart`, $|2x - d| / (4x + d)$ stays bounded away from $0$.
  *Counterexample*: Over $18,000$ exact steps (`experiments/gauss_diophantine_probe.py`), $|2x - d| / (4x + d)$ reaches $1.394 \times 10^{-5}$ at step $6901$ (`mass ~ 2^2119`), consistent with positive invariant density near $w = 1/3$.
- **`CONJ-009` (`[FALSIFIED]` $\to$ `FAIL-004` — Memoryless Fixed-Window LSB $k$-Gram & Mod-6 Digit-Sum Invariants)**:
  *Statement*: Fixed-window synchronous LSB digit pairs of $(x_t, d_t)$ ($k \le 4$ in base 2, $k \le 3$ in base 3, $k \le 2$ in base 6) or base-3 digit sums $(s_3(x_t) \bmod 6, s_3(d_t) \bmod 6)$ omit patterns separating `evenStart` from $\mathcal{H}_1$.
  *Counterexample*: Over $18,000$ exact steps, `256/256` ($100\%$) of 4-bit base-2 pairs, `729/729` ($100\%$) of 3-trit base-3 pairs, `1286/1296` ($99.2\%$) of 2-digit base-6 pairs, and `36/36` ($100\%$) of mod-6 base-3 digit-sum pairs are visited. *(Note: this does NOT exclude general stateful synchronous automata or asynchronous transducers.)*

---

## Active Open Conjectures

- **`CONJ-007` (`[CONJECTURE]` — Non-Halting of Holdouts #623 and #568)**:
  `IsDoesNotHalt target` (and equivalently `IsDoesNotHalt target568` by `isDoesNotHalt_568_iff_623` and `¬ CollatzHalts eraNext evenStart` by `isDoesNotHalt_iff_era_acceleration`).
  *Evidence*: Kernel-verified past $1,100$ steps and mass $4x + d \ge 10^{100}$ (`no_halt_below_googol`), and simulated with exact compressed 3-adic arithmetic through $18,000$ `evenNext` steps reaching $5,521$-bit configurations ($4x + d \approx 10^{1661}$, $> 10^{1589}\times$ beyond upstream's $1.5 \times 10^{72}$ horizon). *(Heuristic Borel–Cantelli hazard sums $< 10^{-1650}$ beyond step $18,000$ are strictly non-rigorous heuristics, not established probabilities.)*
- **`CONJ-008` (`[CONJECTURE]` — Sufficient Zero-Underflow Hypothesis Along the Orbit of `evenStart`)**:
  Every transition from `evenStart = .D 0 7` for all $t \ge 1$ satisfies `NoUnderflowAt s_t` ($\alpha_t \ge \mathrm{minA}(\beta_t)$) and hence operates in the zero-underflow skew-linear regime $U_t = 0$.
  *Evidence & Scope*: Verified on **100% of steps $1..18000$** (`U_t = 0` at every step; $\alpha_4 = 1 \ge \mathrm{minA}(27) = 0$, $\alpha_9 = 2 \ge \mathrm{minA}(104) = 2$, and for $10 \le t \le 18000$, $\min \alpha_t = 75$ at step $15$). **Crucial Qualification (`Underflow.lean`)**: Zero-underflow (`CONJ-008`) is *sufficient* for `CONJ-007`, **NOT necessary**. By `drainB_harmlessB`, `drainBEven_post_underflow_safe`, `evenNext_no_consecutive_underflows`, and `isDoesNotHalt_of_invariant_allowing_underflow`, harmless underflows (`U > 0`) exist infinitely far beyond $2\beta \le 7 \cdot 3^\alpha$ and immediately self-heal into the deep turnaround cone $6x_1 + 6 \le d_1$ where neither halting nor a second consecutive underflow can occur.
- **`CONJ-010` (`[CONJECTURE]` — Ternary-Möbius Equidistribution & Asymptotic Lyapunov Exponent)**:
  While the projective convergence to the 2-branch ternary-Möbius map $F(w)$ (`evenNext_cascade_projective_bound`, `evenNext_turnaround_projective_bound`), its exact Gauss-measure invariance (`ternaryMobius_perron_frobenius_gauss`, `ternaryMobius_preserves_gauss_ratio`), and its exponential era-cylinder law (`eraCylinder_gaussRatio_excess`, `eraCylinder_telescoping_limit_gap`) are now **proved in Lean 4** (`Era.lean`), it remains a **conjecture** that the deterministic discrete orbit $w_t = \frac{d_t}{4x_t + d_t}$ from `evenStart = .D 0 7` equidistributes with respect to $d\mu(w) = \frac{dw}{(1+w)\ln 2}$, with asymptotic bit-growth rate
  $$\lim_{t \to \infty} \frac{\log_2(4x_t + d_t)}{t} = \int_{1/3}^1 \log_2\!\left(\frac{1 + 3w}{2}\right) \frac{dw}{(1 + w)\ln 2} \approx 0.30642055\text{ bits/step}$$
  (empirically `0.306722` over $18,000$ steps) and era cascade-length frequencies $\log_{3/2}\!\left(1 + \frac{4 \cdot 3^r}{(3^{r+1}+1)^2}\right)$.
- **`CONJ-011` (`[CONJECTURE]` — Effective Diophantine Gap After Transient)**:
  Along the orbit of `evenStart`, $|2x_t - d_t| \ge \log_3(4x_t + d_t) + 6$ for all $t \ge 10$ (at $t = 4$, $(x_4, d_4) = (13, 26)$ satisfies $2x_4 = d_4$ and survives by $26 \equiv 2 \pmod 3$), which by `highLevelNext_eq_none_corridor` is sufficient (though stronger than necessary) for `IsDoesNotHalt target`.
