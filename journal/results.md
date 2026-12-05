# Established Mathematical Results

## Upstream Baseline (`[UPSTREAM-VERIFIED]`)
At upstream `google-deepmind/cryptids` commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df`:
- `is_closed_pattern_set` / `has_collatz_reduction`: $D_{\mathrm{cfg}}(a,b,c,d)$ ($c \le 1$) is a closed pattern set for Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`).
- `is_valid_acceleration` / `is_valid_highLevel_acceleration`: `next` on `State` (`start = .D0 0 0 4`) and `highLevelNext` on `HighLevelState` (`highLevelStart = .D 0 7`, reached at raw TM step 66) are sound and complete Collatz-like accelerations (`IsHalt target ↔ CollatzHalts highLevelNext highLevelStart`, `IsDoesNotHalt target ↔ ¬ CollatzHalts highLevelNext highLevelStart`).
- `BusyBeaver/BB6/HardnessEvidence.lean`: Proves only `halting_state_witness` (`.D 1 0`) and `halting_residue_class` (odd $a < d + 3$ halts in 1 step). Upstream **did not** formally prove the even-$a$ parity shield, conditional 3-adic shields, Lyapunov acyclicity, `#568` bisimulation/acceleration, or exact exponential target sets on `#746` / `#644`.

---

## Original Contributions of This Research Session

All theorems marked `[LEAN-LEMMA]` or `[LEAN-MACHINE-THEOREM]` below are compiled and kernel-checked in Lean 4 (`v4.35.0-rc4`) inside `formal/Holdout623/` with **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**, and audited via both `#print axioms` (`⊆ {propext, Classical.choice, Quot.sound}`) and `leanchecker`.

### 1. Universal Parity Shields & Canonical 5-Branch Reduction (`THM-STATE-INV`, `THM-PARITY-A`, `THM-EVEN-REDUCTION`) — `[LEAN-MACHINE-THEOREM]`
- **`stateInv_reachable`, `reachable_H_odd` (`StateInvariant.lean`)**:
  Across the full 6-family `State` space (`D0`, `D1`, `H`, `B`, `A_pos`, `A_zero`), every state reachable from `start = .D0 0 0 4` satisfies a synchronized coupled parity invariant. In particular, every reachable `H a b m` has **odd $a$**, eliminating all `H 0 b m` and `B 1 1 0 d` halting routes.
- **`isHalt_target_iff_reaches_odd_A_rem`, `isDoesNotHalt_target_iff_forall_odd_A_rem` (`StateInvariant.lean`)**:
  Machine-level theorem on `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`: `target` halts from the blank tape **if and only if** `next` reaches `.A_pos 0 0 (2 * j + 1) m` (an *odd*-quotient $A_{\mathrm{rem}}(0, 1, 2j+1, m)$ state) for some $j, m \in \mathbb{N}$.
- **`highLevel_reachable_a_even`, `is_valid_even_acceleration`, `isDoesNotHalt_iff_even_acceleration` (`Parity.lean`)**:
  Every state `.D a d` reachable from `highLevelStart = .D 0 7` satisfies `a % 2 = 0`, completely eliminating Halt Type I (`B5`). Quotienting onto `EvenState.D x d` (representing `.D (2*x) d`, start `evenStart = .D 0 7`) collapses upstream's 8-branch `highLevelNext` into a canonical 5-branch map `evenNext` (`evenNext_eq_exec`) with a single halting mechanism (`evalA` hitting $a = 0, r = 0$).

### 2. Exact 3-adic Halting Criterion & Sharp Exponential Shield (`THM-EVALA-HALT-IFF`, `THM-DRAINB-SHIELD`, `THM-HALT1-CORRIDOR`) — `[LEAN-LEMMA]`
- **`evalA_eq_none_iff` (`Shield.lean`, constructive: `{propext, Quot.sound}`)**:
  $$\mathrm{evalA}(a, k, m) = \mathrm{none} \iff \exists q \in \mathbb{N},\ 2k + 1 = 3^a (6q + 1).$$
- **`drainB_ne_none_of_shield` (`Shield.lean`)**:
  For all $a_0, b_0, d_0 \in \mathbb{N}$ with $a_0 \equiv b_0 \pmod 2$, if $2b_0 \le 7 \cdot 3^{a_0}$, then $\mathrm{drainB}(a_0, b_0, d_0) \ne \mathrm{none}$. Sharp at $2b_0 - 1 = 7 \cdot 3^{a_0}$ for every $a_0 \ge 0$.
- **`highLevelNext_eq_none_corridor` (`Shield.lean`)**:
  For even $a = 2x$, `highLevelNext (.D a d) = none` forces $a \ge 4$ and confines $(a, d)$ to the narrow logarithmic diagonal strip:
  $$-4 - \log_3\!\left(\frac{2a+1}{7}\right) \le a - d \le 5 + \log_3\!\left(\frac{2d+5}{7}\right).$$

### 3. Skew-Linear Transducer Decomposition (`THM-D-COVARIANCE`, `THM-SKEW-LINEAR-DECOMPOSITION`) — `[LEAN-LEMMA]`
- **`evalA_m_add`, `drainB_d_add`, `drainB_eq_none_iff_zero` (`Transducer.lean`)**:
  Universal affine covariance in $d$ across all $(a, b, d_1, d_2) \in \mathbb{N}^4$ (including halting and underflow regimes): `drainB a b (d₁ + d₂)` shifts the output `d'` of `drainB a b d₁` by `+ d₂`, and `drainB a b d = none ↔ drainB a b 0 = none`.
- **`evalA_shift_a`, `drainB_shift_a` (`Transducer.lean`)**:
  Whenever $a \equiv b \pmod 2$ and $2b \le 3^{a + 1}$, `drainB a b d` experiences **zero underflows** (`U = 0`), produces exact mass conservation $2a' + d' = 2a + 3b + d + 2L(b)$ with $a'$ even and $d' \equiv b + d \pmod 2$, and satisfies for **every** $s \in \mathbb{N}$:
  $$\mathrm{drainB}(a + s,\ b,\ d) = \mathrm{some}(\mathrm{.D}\ (a' + s)\ d').$$
- **`evenNext_cascade_even_shift`, `evenNext_cascade_odd_shift`, `evenNext_turnaround_even_shift`, `evenNext_turnaround_odd_shift` (`Transducer.lean`)**:
  Proves that outside the logarithmic strip $2b > 3^{a+1}$:
  1. During **cascade steps**, $d \mapsto d'$ evolves as an **autonomous 1-variable recurrence** independent of $x$ and preserves $d \bmod 2$.
  2. During **turnaround steps**, $d'$ depends only on $(x, d \bmod 2)$ and **flips** $d \bmod 2$.

### 4. Mass Conservation, Strict Lyapunov Acyclicity, Finite Ancestor Trees & Googol Horizon (`Lyapunov.lean`, `Cascade.lean`) — `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`
- **`highLevelNext_mass_strict_mono`, `evenNext_mass_strict_mono`, `highLevelNext_acyclic` (`Lyapunov.lean`, `Cascade.lean`)**:
  Every transition strictly increases $M(x, d) = 4x + d = 2a + d$ by at least $+5$, ruling out periodic cycles across the entire accelerated state space.
- **`evenNext_reachesIn_mass_bound` (`Cascade.lean`)**:
  Every $n$-step trajectory `s₀ →^n s₁` satisfies `evenMass s₀ + 5 * n ≤ evenMass s₁`; hence **every** configuration `s₁ : EvenState` has a strictly finite backward ancestor forest in $\mathbb{N}^2$ of depth $\le \lfloor \mathrm{evenMass}(s_1) / 5 \rfloor$.
- **`garden_of_eden_ten_halting_states` (`Cascade.lean`)**:
  Certifies 10 explicit 1-step halting states in `EvenState` (`D(2,2)`, `D(3,1)`, `D(5,10)`, `D(6,7)`, `D(6,9)`, `D(7,12)`, `D(8,14)`, `D(9,13)`, `D(12,19)`, `D(14,28)`) that have **zero predecessors** anywhere in $\mathbb{N}^2$.
- **`exact_backward_basin_le_100` (`Cascade.lean`)**:
  Exact global `iff` theorem over all of $\mathbb{N}^2$: a state `s : EvenState` reaches a halting configuration `sh` with `evenMass sh ≤ 100` **if and only if** `s ∈ backwardBasinLe100` (41 states total out of $\mathbb{N}^2$: 24 immediate halting states and 17 strict ancestors, terminating completely at backward depth `4`).
- **`no_halt_below_googol`, `isCryptid_623` (`Cascade.lean`)**:
  Formal `IsCryptid target` certificate (`ps.length = 2 ≤ 16`) and kernel-verified certificate (via pure `decide` on `stepEvenExec`) proving that `evenStart = .D 0 7` executes $\ge 1,100$ accelerated steps without halting, reaches mass $4x + d \ge 10^{100}$ (one googol), and never reaches any halting configuration of mass $< 10^{100}$ over all infinite time.

### 5. Complete Guarded Two-DFA Bisimulation & Acceleration of Sibling Holdout #568 (`Sibling568.lean`) — `[LEAN-MACHINE-THEOREM]`
- **`isHalt_568_iff_623`, `isDoesNotHalt_568_iff_623` (`Sibling568.lean`)**:
  Formalizes a compact **22-state guarded two-DFA** $(14 \text{ left states} \times 8 \text{ right states})$ invariant proving directly in Lean 4 that every configuration reachable from `init []` on `#623` has symbol `0` immediately to the left whenever head `F` scans `1`, whence `#623` (`F1 = 0LA`) and `#568` (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`, excluded upstream while proof work continued) synchronize in 3 vs 5 steps to the identical configuration `1 0 [r]_C` and are halting-equivalent on the blank tape.
- **`is_closed_pattern_set_568`, `has_collatz_reduction_568`, `isCryptid_568`, `is_valid_highLevel_acceleration_568`, `is_valid_even_acceleration_568` (`Sibling568.lean`)**:
  Establishes full `IsClosedPatternSet`, `IsCryptid`, and `IsValidAcceleration` directly for `#568`, joining `#623`'s exact trajectory at `.D 6 14` (`evenD3_14 = .D 3 14`).

### 6. Cross-Cryptid Cascade Generalizations on Holdouts #746 and #644 (`RelatedCryptids.lean`) — `[LEAN-MACHINE-THEOREM]`
- **Holdout #746 (`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`)**:
  - `isCryptid_746`, `even_b_step_746`, `expTarget746_halts`, `isHalt_746_iff_reaches_expTarget`, `isDoesNotHalt_746_iff_avoids_expTarget`:
    Proves the even-`b` parity shield and establishes that `#746` halts from the blank tape **if and only if** `highLevelNext` reaches `.C (4 * 2^n - n - 4) 0` for some $n \in \mathbb{N}$ ($\{0, 3, 10, 25, 56, \dots\}$), **correcting** the informal `- 6` constant in upstream `Hardness.lean` (line 407) to `- 4`.
- **Holdout #644 (`1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`)**:
  - `isCryptid_644`, `odd_d_step_644`, `reload_safe_644`, `portal_eq_halt_iff_base4_644`, `isHalt_644_iff_reaches_base4Target`, `isDoesNotHalt_644_iff_avoids_base4Target`:
    Proves the odd-`d` parity shield, proves that secondary `rem = 1` reloads `.E 0 (16 * 2^k - 12)` ($k \ge 1$) **never** halt or re-reload (`reload_safe_644`), and proves a `mod 4` congruence obstruction eliminating all odd cascade depths $k$, **strengthening** upstream `Hardness.lean`'s $2^{k+3}$ condition to the pure **base-4** portal sequence:
    $$b = 4 \cdot 4^{r+1} - r - 6 \in \{10, 57, 248, 1015, 4086, \dots\}, \qquad d = 2b + 1.$$

### 7. Exact 18,000-Step Compressed Simulation, Zero-Underflow Observation & Gauss Continued-Fraction Law — `[OBSERVATION]` / `[INFORMAL-PROOF]`
- **`OBS-ZERO-UNDERFLOW-18000` (`experiments/gauss_diophantine_probe.py`)**:
  Using an $O(1)$-per-bit-run compressed 3-adic evaluator (`evalA_fast`, cross-checked 100% against recursive `evalA`), we computed $18,000$ exact `evenNext` transitions from `evenStart = .D 0 7` in $81.3\text{s}$, reaching $5,521$-bit configurations ($4x + d \approx 10^{1661}$, $> 10^{1589}\times$ beyond upstream's $1.5 \times 10^{72}$ horizon). Across **all $18,000$ steps**, **zero underflows ($U = 0$)** occur ($\alpha_t \ge 75$ for all $10 \le t \le 18000$).
- **`OBS-GAUSS-DENSITY` (`[INFORMAL-PROOF]` of asymptotic renormalization, `[OBSERVATION]` of ergodic fit)**:
  Projecting an era of $r = \lfloor \frac{x}{d} \rfloor$ cascade steps plus 1 turnaround onto $u = \frac{2x}{d} \in (0, 1)$ at turnarounds yields up to $O(\frac{\log M}{M})$ the **Gauss continued-fraction map** $u \mapsto \{1 / u\}$ with invariant measure $\rho(u) = \frac{1}{(1+u)\ln 2}$ (matching empirical decile frequencies over $18,000$ steps within $\pm 0.0032$) and analytic Lyapunov growth $\lambda = \approx 0.306425$ bits/step (empirical: `0.306722`).
