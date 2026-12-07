# Established Mathematical Results

## Upstream Baseline (`[UPSTREAM-VERIFIED]`)
At upstream `google-deepmind/cryptids` commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df`:
- `is_closed_pattern_set` / `has_collatz_reduction`: $D_{\mathrm{cfg}}(a,b,c,d)$ ($c \le 1$) is a closed pattern set for Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`).
- `is_valid_acceleration` / `is_valid_highLevel_acceleration`: `next` on `State` (`start = .D0 0 0 4`) and `highLevelNext` on `HighLevelState` (`highLevelStart = .D 0 7`, reached at raw TM step 66) are sound and complete Collatz-like accelerations (`IsHalt target ↔ CollatzHalts highLevelNext highLevelStart`, `IsDoesNotHalt target ↔ ¬ CollatzHalts highLevelNext highLevelStart`).
- `BusyBeaver/BB6/HardnessEvidence.lean`: Proves only `halting_state_witness` (`.D 1 0`) and `halting_residue_class` (odd $a < d + 3$ halts in 1 step). Upstream **did not** formally prove the even-$a$ parity shield, conditional 3-adic shields, Lyapunov acyclicity, `#568` bisimulation/acceleration, single-layer transducer reduction, harmless-underflow recovery, era-return acceleration, or exact exponential target sets on `#746` / `#644`.

---

## Original Contributions Across Research Sessions 1 & 2

All theorems marked `[LEAN-LEMMA]` or `[LEAN-MACHINE-THEOREM]` below (189 `#print axioms`-audited theorems across 20 modules) are compiled and kernel-checked in Lean 4 (`v4.35.0-rc4`) inside `formal/Holdout623/` with **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**, and audited via both `#print axioms` (`⊆ {propext, Classical.choice, Quot.sound}`) and `leanchecker`.

### 1. Universal Parity Shields & Canonical 5-Branch Reduction (`StateInvariant.lean`, `Parity.lean`) — `[LEAN-MACHINE-THEOREM]`
- **`stateInv_reachable`, `reachable_H_odd` (`StateInvariant.lean`)**:
  Across the full 6-family `State` space (`D0`, `D1`, `H`, `B`, `A_pos`, `A_zero`), every state reachable from `start = .D0 0 0 4` satisfies a synchronized coupled parity invariant. In particular, every reachable `H a b m` has **odd $a$**, eliminating all `H 0 b m` and `B 1 1 0 d` halting routes.
- **`isHalt_target_iff_reaches_odd_A_rem`, `isDoesNotHalt_target_iff_forall_odd_A_rem` (`StateInvariant.lean`)**:
  Machine-level theorem on `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`: `target` halts from the blank tape **if and only if** `next` reaches `.A_pos 0 0 (2 * j + 1) m` (an *odd*-quotient $A_{\mathrm{rem}}(0, 1, 2j+1, m)$ state) for some $j, m \in \mathbb{N}$.
- **`highLevel_reachable_a_even`, `is_valid_even_acceleration`, `isDoesNotHalt_iff_even_acceleration` (`Parity.lean`)**:
  Every state `.D a d` reachable from `highLevelStart = .D 0 7` satisfies `a % 2 = 0`, completely eliminating Halt Type I (`B5`). Quotienting onto `EvenState.D x d` (representing `.D (2*x) d`, start `evenStart = .D 0 7`) collapses upstream's 8-branch `highLevelNext` into a canonical 5-branch map `evenNext` (`evenNext_eq_exec`) with a single halting mechanism (`evalA` hitting $a = 0, r = 0$).

### 2. Exact 3-adic Halting Criterion & Sharp Exponential Shield (`Shield.lean`) — `[LEAN-LEMMA]`
- **`evalA_eq_none_iff` (`Shield.lean`, constructive: `{propext, Quot.sound}`)**:
  $$\mathrm{evalA}(a, k, m) = \mathrm{none} \iff \exists q \in \mathbb{N},\ 2k + 1 = 3^a (6q + 1).$$
- **`drainB_ne_none_of_shield` (`Shield.lean`)**:
  For all $a_0, b_0, d_0 \in \mathbb{N}$ with $a_0 \equiv b_0 \pmod 2$, if $2b_0 \le 7 \cdot 3^{a_0}$, then $\mathrm{drainB}(a_0, b_0, d_0) \ne \mathrm{none}$. Sharp at $2b_0 - 1 = 7 \cdot 3^{a_0}$ for every $a_0 \ge 0$.
- **`highLevelNext_eq_none_corridor` (`Shield.lean`)**:
  For even $a = 2x$, `highLevelNext (.D a d) = none` forces $a \ge 4$ and confines $(a, d)$ to the narrow logarithmic diagonal strip:
  $$-4 - \log_3\!\left(\frac{2a+1}{7}\right) \le a - d \le 5 + \log_3\!\left(\frac{2d+5}{7}\right).$$

### 3. Skew-Linear Transducer Decomposition (`Transducer.lean`) — `[LEAN-LEMMA]`
- **`evalA_m_add`, `drainB_d_add`, `drainB_eq_none_iff_zero` (`Transducer.lean`)**:
  Universal affine covariance in $d$ across all $(a, b, d_1, d_2) \in \mathbb{N}^4$ (including halting and underflow regimes): `drainB a b (d₁ + d₂)` shifts the output `d'` of `drainB a b d₁` by `+ d₂`, and `drainB a b d = none ↔ drainB a b 0 = none`.
- **`evalA_shift_a`, `drainB_shift_a`, `evenNext_cascade_*_shift`, `evenNext_turnaround_*_shift` (`Transducer.lean`)**:
  Whenever $a \equiv b \pmod 2$ and $2b \le 3^{a + 1}$, `drainB a b d` experiences **zero underflows** (`U = 0`) and satisfies $\mathrm{drainB}(a + s, b, d) = \mathrm{some}(\mathrm{.D}\ (a' + s)\ d')$ for every $s \in \mathbb{N}$. Outside $2b > 3^{a+1}$, cascade steps evolve $d \mapsto d'$ autonomously preserving $d \bmod 2$, while turnaround steps determine $d'$ from $(x, d \bmod 2)$ and flip $d \bmod 2$.

### 4. Mass Conservation, Strict Lyapunov Acyclicity, Finite Ancestor Trees & Googol Horizon (`Lyapunov.lean`, `Cascade.lean`) — `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`
- **`highLevelNext_mass_strict_mono`, `evenNext_mass_strict_mono`, `highLevelNext_acyclic` (`Lyapunov.lean`, `Cascade.lean`)**:
  Every transition strictly increases $M(x, d) = 4x + d = 2a + d$ by at least $+5$, ruling out periodic cycles across the entire accelerated state space.
- **`evenNext_reachesIn_mass_bound` (`Cascade.lean`)**:
  Every $n$-step trajectory `s₀ →^n s₁` satisfies `evenMass s₀ + 5 * n ≤ evenMass s₁`; hence **every** configuration `s₁ : EvenState` has a strictly finite backward ancestor forest in $\mathbb{N}^2$ of depth $\le \lfloor \mathrm{evenMass}(s_1) / 5 \rfloor$.
- **`garden_of_eden_ten_halting_states` (`Cascade.lean`)**:
  Certifies 10 explicit 1-step halting states in `EvenState` (`D(2,2)`, `D(3,1)`, `D(5,8)`, `D(7,11)`, `D(8,11)`, `D(9,13)`, `D(11,20)`, `D(12,19)`, `D(15,30)`, `D(16,29)`) that have **zero predecessors** anywhere in $\mathbb{N}^2$.
- **`exact_backward_basin_le_100` (`Cascade.lean`)**:
  Exact global `iff` theorem over all of $\mathbb{N}^2$: a state `s : EvenState` reaches a halting configuration `sh` with `evenMass sh ≤ 100` **if and only if** `s ∈ backwardBasinLe100` (41 states total out of $\mathbb{N}^2$: 24 immediate halting states and 17 strict ancestors, terminating completely at backward depth `4`).
- **`no_halt_below_googol`, `isCryptid_623` (`Cascade.lean`)**:
  Formal `IsCryptid target` certificate (`ps.length = 2 ≤ 16`) and kernel-verified certificate proving that `evenStart = .D 0 7` executes $\ge 1,100$ accelerated steps without halting, reaches mass $4x + d \ge 10^{100}$ (one googol), and never reaches any halting configuration of mass $< 10^{100}$ over all infinite time.

### 5. Complete Guarded Two-DFA Bisimulation & Acceleration of Sibling Holdout #568 (`Sibling568.lean`) — `[LEAN-MACHINE-THEOREM]`
- **`isHalt_568_iff_623`, `isDoesNotHalt_568_iff_623`, `is_closed_pattern_set_568`, `isCryptid_568`, `is_valid_even_acceleration_568` (`Sibling568.lean`)**:
  Formalizes a compact **22-state guarded two-DFA** $(14 \times 8)$ invariant proving directly in Lean 4 that Holdout #568 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`) is halting-equivalent to `#623` on the blank tape and shares the identical `evenNext` trajectory starting at `evenD3_14 = .D 3 14`.

### 6. Cross-Cryptid Cascade Generalizations on Holdouts #746 and #644 (`RelatedCryptids.lean`) — `[LEAN-MACHINE-THEOREM]`
- **Holdout #746**: `isCryptid_746`, `even_b_step_746`, `isHalt_746_iff_reaches_expTarget`, `isDoesNotHalt_746_iff_avoids_expTarget` — proves `#746` halts iff `highLevelNext` reaches `.C (4 * 2^n - n - 4) 0`, **correcting** upstream `Hardness.lean`'s `- 6` constant to `- 4`.
- **Holdout #644**: `isCryptid_644`, `odd_d_step_644`, `reload_safe_644`, `isHalt_644_iff_reaches_base4Target`, `isDoesNotHalt_644_iff_avoids_base4Target` — proves secondary `rem = 1` reloads never halt and refines upstream's $2^{k+3}$ condition to the pure **base-4** portal sequence $b = 4 \cdot 4^{r+1} - r - 6$, $d = 2b + 1$.

### 7. Global Single-Layer `{-1, +1, +3}`-Ternary Reduction, Sharp Digit-Sum Sandwich & Sector Injectivity (`SingleLayer.lean`) — `[LEAN-LEMMA]`
- **`drainBSingle_eq_drainB` (`SingleLayer.lean`)**:
  Eliminates the inner `evalA` loop **globally** across all $(a, b, d) \in \mathbb{N}^3$ (including halting and underflow regimes), collapsing `drainB` to a single-layer 3-branch recurrence in the canonical `{-1, +1, +3}`-ternary system (`3j + 1`, `3j + 2 = 3(j+1) - 1`, `3j + 3`).
- **`drainB_d_ge_three_mul`, `drainB_a_lt_add_b` (`SingleLayer.lean`)**:
  Universal bounds holding across **all** regimes (including arbitrary harmless underflows): whenever `drainB a b d = some (.D a' d')`, $d + 3b \le d'$ and (for $b \ge 1$) $a' < a + b$.
- **`drainB_eq_of_ge_minA`, `minA_le_of_parity_pow3`, `theta_eq_two_roundsL_sub_deltaA` (`SingleLayer.lean`)**:
  Defines the exact minimum non-underflowing reserve `minA b` and canonical 1-variable functions `theta`, `psi`, `deltaA`, `roundsL` satisfying $\theta(b) = 2\,\mathrm{roundsL}(b) - 2\,\mathrm{deltaA}(b)$ and `drainB a b d = some (.D ((a : ℤ) + deltaA b).toNat (psi b + d))` whenever $a \ge \mathrm{minA}(b)$ (which holds whenever $a \equiv b \pmod 2$ and $2b \le 3^{a+1}$).
- **`theta_and_roundsL_le_of_pow3`, `psi_sharp_sandwich`, `psi_extremal_low`, `psi_extremal_high` (`SingleLayer.lean`)**:
  Whenever $2b \le 3^m$, $\mathrm{roundsL}(b) \le m$ and
  $$3b \le \psi(b) \le 3b + 4m,$$
  with **both** bounds attained with exact equality infinitely often: $\psi\!\left(\frac{3^{m+1}-3}{2}\right) = 3 \cdot \frac{3^{m+1}-3}{2}$ ($\theta = 0$) and $\psi\!\left(\frac{3^m - 1}{2}\right) = 3 \cdot \frac{3^m - 1}{2} + 4m$ ($\theta = 4m$).
- **`psi_step_two_ge`, `psi_injective_of_parity` (`SingleLayer.lean`)**:
  $\psi(b) + 2 \le \psi(b + 2)$ for all $b \in \mathbb{N}$; hence $\psi$ is strictly increasing and injective on each parity sector ($b_1 \equiv b_2 \pmod 2$).

### 8. Harmless-Underflow Survival, Post-Underflow Self-Healing & Infinite Mod-54 Garden-of-Eden Sequence (`Underflow.lean`) — `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`
- **`drainB_zero_pow3_sub_one`, `drainB_harmlessB`, `drainB_zero_six_mul_recovery` (`Underflow.lean`)**:
  Proves that zero-underflow (`CONJ-008`) is **not necessary** for survival: constructs the explicit two-parameter parity-matched family `harmlessB a m` ($a \equiv \mathrm{harmlessB}(a, m) \pmod 2$, $2\,\mathrm{harmlessB}(a, m) \ge 8 \cdot 3^a + 1$ and $\ge 3^m$, arbitrarily far beyond the $2b \le 7 \cdot 3^a$ shield) experiencing genuine underflow ($a < \mathrm{minA}(b)$) while never halting, alongside exact `a = 0` recovery on $b = 6q$ (`drainB 0 (6*q) d = drainB 1 (2*q - 1) (d + 12*q + 3)`).
- **`drainB_underflow_a_le`, `drainBEven_post_underflow_safe`, `evenNext_no_consecutive_underflows` (`Underflow.lean`)**:
  **Post-underflow self-healing reset**: whenever any parity-matched transition experiences a harmless underflow ($\alpha_0 < \mathrm{minA}(\beta_0)$) and survives to `s₁ = .D x₁ d₁`, its output is crushed into the deep turnaround zone $6x_1 + 6 \le d_1$, guaranteeing `NoUnderflowAt s₁` (zero underflows on the next step) and `evenNext s₁ ≠ none` (**two consecutive underflowing steps can never occur**).
- **`isDoesNotHalt_of_invariant_allowing_underflow` (`Underflow.lean`)**:
  Machine-level proof criterion establishing `IsDoesNotHalt target` from any forward-closed predicate $I$ permitting arbitrary harmless underflows (`SafeStepAllowingUnderflow`).
- **`predecessor_of_halt1_no_underflow`, `halt1_unique_predecessor_per_cone`, `unbounded_garden_of_eden_halting_states`, `infinite_garden_of_eden_halting_sequence` (`Underflow.lean`)**:
  Proves that no underflowing step can ever land in $\mathcal{H}_1$ (`6x_1 + 6 \le d_1` vs halting corridor), each halting state has $\le 1$ Cascade and $\le 1$ Turnaround predecessor, and by **Archimedean density separation modulo 54** (19 explicit 1-step halting families `halt54ByIdx` per period of 54 vs at most 18 values of $\psi(b)$ via $\psi(b) \ge 3b$), constructs a strictly increasing infinite sequence $g : \mathbb{N} \to \mathrm{EvenState}$ of global **Garden-of-Eden 1-step halting states** with zero predecessors anywhere in $\mathbb{N}^2$.

### 9. Exact Fuel-Free Era-Return Map, Mass-Shear Coordinates & Ternary-Möbius vs Gauss Dynamics (`Era.lean`) — `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`
- **`evenNext_even_cascade_mass_law`, `evenNext_odd_cascade_mass_law`, `evenNext_even_turnaround_mass_law`, `evenNext_odd_turnaround_mass_law`, `evenNext_cascade_projective_bound`, `evenNext_turnaround_projective_bound` (`Era.lean`)**:
  In mass-shear coordinates $(M, d) = (4x + d, d)$, proves the exact zero-underflow laws:
  - Cascade: $M' = M + 2\,\mathrm{roundsL}(b) + c_M$, $d' = 3d + \theta(b) + c_d$, so $|d' - 3d| \le 4m + 14$ whenever $2(d+3) \le 3^m$ (projectively $w' = 3w + O(\frac{\log M}{M})$ on $w = d/M < 1/3$).
  - Turnaround: $4M' = M + 3d + 8\,\mathrm{roundsL}(b) + C_M$, $4d' = 3(M - d) + 4\theta(b) + C_d$, so $|(M + 3d)d' - 3(M - d)M'| \le (16m + 24)M'$ (projectively $w' = \frac{3(1-w)}{1+3w} + O(\frac{\log M}{M})$ on $w \in [1/3, 1)$).
- **`evenNext_cascade_x_lt`, `cascadeRun`, `eraNext`, `is_valid_era_acceleration`, `isHalt_iff_era_acceleration`, `isDoesNotHalt_iff_era_acceleration` (`Era.lean`)**:
  Proves $x' < x$ across **every** non-halting cascade step (even under harmless underflow, via `drainB_a_lt_add_b`), defines the fuel-free multi-step cascade macro-step `cascadeRun` and turnaround-to-turnaround Era-Return map `eraNext`, and proves `IsValidAcceleration target evenStart evenEncode eraNext`.
- **`cascadeIter_shift_x`, `eraNext_turnaround_parity_flip` (`Era.lean`)**:
  Proves multi-step cascade $x$-shift covariance across $r$ cascade steps and proves that every zero-underflow era starting at a turnaround state `.D x d` (past $x = 0, d$ odd) **strictly flips turnaround parity**: $d' \bmod 2 = 1 - (d \bmod 2)$.
- **`ternaryMobius_maps_unit_interval`, `ternaryMobius_perron_frobenius_gauss`, `ternaryMobius_preserves_gauss_ratio`, `eraBoundary_strict_mono`, `eraBranch_uniform_expansion`, `eraCylinder_gaussRatio_excess`, `eraCylinder_telescoping_limit_gap` (`Era.lean`)**:
  Resolves the exact relationship to Gauss continued-fraction dynamics:
  1. The projective limit `ternaryMobius` ($w \mapsto 3w$ vs $\frac{3(1-w)}{1+3w}$) satisfies the exact **Perron–Frobenius identity** preserving the Gauss density $\rho(w) = \frac{1}{1+w}$ and interval ratios $\frac{1+b}{1+a}$.
  2. However, the $r$-cascade turnaround partition $y_r = \frac{3^{r+1}-1}{3(3^r+1)} \uparrow 1$ (`eraBranch r y = 3^r \cdot \frac{3(1-y)}{1+3y}`) has **exponentially decaying** cylinder Gauss ratios $1 + \frac{4 \cdot 3^r}{(3^{r+1}+1)^2}$ (`eraCylinder_gaussRatio_excess`), telescoping to $\frac{3}{2} - \mathrm{gaussRatio}(y_0, y_N) = \frac{3}{3^{N+1} + 3}$ (`eraCylinder_telescoping_limit_gap`), proving that `eraNext` is a **ternary-Möbius contraction** ($\Theta(3^{-r})$ tail) rather than Euclidean continued fractions ($\Theta(r^{-2})$ tail).

### 10. 2-Adic Sublattice Law, Global Cone Predecessor Uniqueness & Universal 2D Modular Surjectivity (`Valuation.lean`) — `[LEAN-LEMMA]`
- **`theta_mod_four_law` (`Valuation.lean`)**:
  Proves $(\theta(b) + 2b + 2\,\mathrm{roundsL}(b)) \bmod 4 = 0$ for all $b \in \mathbb{N}$. Combined with $\theta(b) = 2\,\mathrm{roundsL}(b) - 2\,\mathrm{deltaA}(b)$ and $\mathrm{deltaA}(b) \equiv b \pmod 2$, this cuts out an exact index-8 2-adic sublattice on $(\theta(b), \mathrm{roundsL}(b), \mathrm{deltaA}(b))$.
- **`predecessor_no_underflow_of_lt_cone`, `evenNext_unique_predecessor_per_cone_of_lt` (`Valuation.lean`)**:
  Generalizes backward predecessor uniqueness from 1-step halting states to **all** states `.D x' d'` (halting or non-halting) outside the deep turnaround cone ($d' < 6x' + 6$, $d' \ne 14$): every predecessor has zero underflows (`NoUnderflowAt`), and `.D x' d'` has at most 1 Cascade predecessor and at most 1 Turnaround predecessor globally across all of `EvenState` (global in-degree $\le 2$).
- **`psi_surjective_mod`, `tauCas_surjective_mod`, `evenNext_surjective_mod2D` (`Valuation.lean`)**:
  Proves via `{1, 3}`-ternary word perturbations and prime-to-3 Euler/pigeonhole periodicity that zero-underflow cascade transitions surject onto **every** $(r_1 \bmod M_1,\ r_2 \bmod M_2)$ congruence class for all $M_1, M_2 \ge 1$, formally proving the modular/profinite obstruction (`FAIL-006`).

### 11. 18,000-Step Exact Compressed Trajectory (`[OBSERVATION]`)
- **`OBS-ZERO-UNDERFLOW-18000` (`experiments/gauss_diophantine_probe.py`)**:
  Over $18,000$ exact `evenNext` transitions from `evenStart = .D 0 7` (reaching $5,521$-bit integers, $4x + d \approx 10^{1661}$), **zero underflows ($U = 0$)** occur ($\alpha_t \ge 75$ for all $10 \le t \le 18000$), turnaround $d$-parity alternates $0, 1, 0, 1, \dots$ universally, and empirical deciles of $w_t = d_t / (4x_t + d_t)$ match the ternary-Möbius invariant Gauss measure $\frac{dw}{(1+w)\ln 2}$ within $\pm 0.0032$ (motivating `CONJ-008` and `CONJ-010`).

### 12. $v_3(b+1)$ Underflow Trichotomy, Sharp Universal 2-Era Growth & Unconditional CTL Impossibility (`GrowthAndAutomata.lean`) — `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`
- **`drainB_zero_pow3_mul_reduce`, `drainB_zero_pow3_trichotomy` (`GrowthAndAutomata.lean`)**:
  Classifies `drainB 0 b d` at $a = 0$ via the 3-adic valuation $b + 1 = 3^m u$ ($u \ge 1, 3 \nmid u$):
  1. $u = 1$ ($b = 3^m - 1$): harmless completion at $a' = 0$ (`some (.D 0 (d + 3^m + 2m - 1))`);
  2. $u \equiv 2 \pmod 3$: fatal halt (`none`);
  3. $u \equiv 1 \pmod 3, u \ge 4$: immediate bounce-back recovery to `drainB 1 q d''` ($q = (u - 4)/3$).
- **`eraNext_eq_some_of_harmless_underflow`, `cascadeRun_eq_none_imp_pure_zero_underflow`, `eraNext_eq_none_imp_noUnderflowAt` (`GrowthAndAutomata.lean`)**:
  Proves that any harmless underflow immediately lands in the Turnaround cone (`IsCascadeState = false`), terminating the era safely; hence **zero harmless underflows can ever occur anywhere inside a halting era**. Also proves `.D 0 0` is a global Garden-of-Eden state (`garden_of_eden_zero_zero`) and the unique predecessor of `evenStart = .D 0 7` (`evenStart_unique_predecessor`).
- **`drainB_two_a_add_d_ge`, `eraNext_turnaround_bounds`, `eraNext_two_step_exponential_growth`, `era_even_steps_exp_growth` (`GrowthAndAutomata.lean`)**:
  Establishes universal monotonicity of $Q(a, b, d) = 2a + 3b + d$ across **all** micro-steps (including harmless underflows), yielding the **sharp universal 2-era exponential growth theorem** across all Turnaround states:
  $$3\,\mathrm{evenMass}(s_0) + 15 \le 2\,\mathrm{evenMass}(s_2), \qquad 3^k\,\mathrm{evenMass}(s_0) \le 2^k\,\mathrm{evenMass}(s_{2k}),$$
  bounding backward era depth logarithmically by $O(\log_{3/2} M)$ (cross-checked exhaustively across `521,102` turnaround states in `experiments/automata_and_basin_probe.py`, with exact backward `eraNext` basin density `9,954 / 5,341,333 = 0.186%` up to $M \le 8000$).
- **`exists_halt_mod_pow3`, `halt1_dense_mod2D`, `orbit_reaches_large_both_of_nonhalt`, `ctlCheck_target_eq_false`, `ctlCheck_target568_eq_false` (`GrowthAndAutomata.lean`)**:
  Proves 1-step halting states occur arbitrarily far out ($x \ge N, d \ge N$) in **every** 2D residue class $(r_x \bmod M, r_d \bmod M)$ for all $M \ge 1$, and combines this with finite-DFA pumping along `orbit_reaches_large_both_of_nonhalt` to prove **unconditionally** that no Two-DFA regular closed tape language certificate (`BusyBeaver.CtlCert.ctlCheck`) of any finite state count $(n_L, n_R) \in \mathbb{N}^2$ exists for either `#623` or `#568` (`FAIL-008`).

### 13. Pure Base-3 Coordinates, Exponential Underflow Strip & Arbitrary-Horizon Safe Cascade Towers (`RecoveryAndBackward.lean`) — `[LEAN-LEMMA]`
- **`highLevelNext_even_pure_base3` (`RecoveryAndBackward.lean`)**:
  Proves that on the invariant sector $a \equiv 0 \pmod 2$, `highLevelNext (.D a d)` involves **zero divisions or multiplications by $2$**: every branch is a pure base-3 `drainB` call or affine shift in $(a, d)$.
- **`two_deltaA_add_theta_eq`, `evenNext_cascade_mass_eq`, `evenNext_turnaround_mass_eq` (`RecoveryAndBackward.lean`)**:
  Establishes exact zero-underflow mass-increment identities: $M' = M + 4 + 2\,\mathrm{roundsL}(\beta)$ on Cascade steps and $M' = 2x_0 + 2d_0 + (8\text{ or }5) + 2\,\mathrm{roundsL}(\beta_0)$ on non-shortcut Turnaround steps.
- **`drainB_underflow_exp_bound`, `evenNext_underflow_exp_bound`, `predecessor_no_underflow_of_lt_pow3`, `evenNext_unique_predecessor_per_cone_of_lt_pow3` (`RecoveryAndBackward.lean`)**:
  Sharpens the linear post-underflow cone $6x_1 + 6 \le d_1$ to the **exponential logarithmic boundary strip** $3^{2x_1 + 2} + 3 \le 2d_1$: every state `.D x' d'` with $2d' < 3^{2x' + 2} + 3$ ($d' \ne 14$) has zero underflowing predecessors and at most 1 Cascade + 1 Turnaround predecessor globally across `EvenState` (in-degree $\le 2$).
- **`theta_le_add_four`, `psi_le_four_mul_add_four`, `minA_le_self`, `deltaA_linear_bounds`, `cascade_safe_tower`, `post_underflow_multi_step_safe_tower` (`RecoveryAndBackward.lean`)**:
  Proves that whenever $5^k (2d + 14) \le 2x$, `.D x d` executes $k$ consecutive Cascade transitions with zero underflows and zero halting (`SafeZeroUnderflowSteps k`), and consequently **every harmless underflow surviving to `.D x₁ d₁` guarantees an arbitrary-horizon tower of $k + 1$ consecutive safe zero-underflow steps** (`1` Turnaround + $k = \Theta(x_1)$ Cascades since $3^2 = 9 > 5$).
- **Complete Backward Preimage DAG & Exact Parametric 1-Era Halting Fiber Verification (`[OBSERVATION]` / `[INFORMAL-PROOF]`, `experiments/backward_tree_and_psi_probe.py`, `experiments/era_halting_fiber_probe.py`)**:
  - Computed the complete finite backward `evenNext` preimage DAG across all `20,054` 1-step halting states up to $M \le 25{,}000$: `58,192` total states, `26,455` Garden-of-Eden leaves (`45.23%` of $\mathcal{H}_1$ die at height `0`, governed by the $4/9, 2/9, 2/9, 1/9$ parity-sector $\psi$-image law), maximum tree height `21` steps, and `0` hits on `(0, 7)`.
  - Verified with **zero mismatches across `2,042,397` Turnaround states** (`x_0 < 600, d_0 \le 4000`, `2,822` halting states) that `eraNext (.D x_0 d_0) = none` iff $d_0$ hits the disjoint finite fiber $\mathrm{eraFiberBase}(x_0, d_0 \bmod 2, r) + \mathrm{HaltAlpha}(\beta_r(x_0, d_0 \bmod 2))$.

### 14. Global `tauCas` Injectivity & Exact Parametric Era Halting Fibers (`EraFiber.lean`) — `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`
- **`tauCas_ge_three_mul`, `tauCas_injective`, `tauCasIter_injective` (`EraFiber.lean`)**:
  Proves global injectivity of the cascade $d$-map $\tau_{\mathrm{cas}} : \mathbb{N} \to \mathbb{N}$ and all iterates $\tau_{\mathrm{cas}}^{[k]}$ on $\mathbb{N}$ via parity preservation and `psi_injective_of_parity`.
- **`casBase2X_sub_deltaA_ge_minA`, `casBase2X_strict_gap`, `casBase2X_disjoint_lt`, `eraFiberBase_disjoint_lt` (`EraFiber.lean`)**:
  Defines the exact parametric 1-era halting fiber base $B_k(x_0, p) = \mathrm{eraFiberBase}(x_0, p, k)$ and proves strict monotone separation $B_k(x_0, p) + \mathrm{minA}(\beta_k) < B_{k+1}(x_0, p)$, guaranteeing pairwise disjointness of halting windows across all cascade depths $k \ge 0$.
- **`cascadeRun_eq_none_iff_fiber`, `eraNext_eq_none_iff_fiber`, `isDoesNotHalt_target_iff_avoids_era_fibers`, `isDoesNotHalt_568_iff_avoids_era_fibers` (`EraFiber.lean`)**:
  Proves unconditionally that a non-shortcut Turnaround state `.D x₀ d₀` halts in 1 era iff $\exists k,\ d_0 - B_k(x_0, d_0 \bmod 2) \in \mathcal{H}(\beta_k(x_0, d_0 \bmod 2))$, reducing `IsDoesNotHalt target` and `IsDoesNotHalt target568` to avoiding the exact parametric family $B_k(x_t, d_t \bmod 2) + \mathcal{H}(\beta_k)$.

### 15. Exact Closed-Form Skew-Linear Era-Return Map & Backward Preimage Uniqueness (`EraReturnMap.lean`) — `[LEAN-LEMMA]`
- **`turnInitD_mod_two`, `turnInitD_injective`, `casBase2X_succ_sub`, `eraFiberBase_succ_sub`, `eraFiberBase_mod_two`, `eraFiberBase_partition` (`EraReturnMap.lean`)**:
  Proves global injectivity of `turnInitD`, exact gap identities $B_{r+1}(x_0, p) - B_r(x_0, p) = \mathrm{casOffset}(\tau_{\mathrm{cas}}^{[r]}(d_{\mathrm{init}}))$, parity constancy $B_r(x_0, p) \equiv 1 - p \pmod 2$, and the complete ordered partition of $\mathbb{N}$ by $\{B_r(x_0, p)\}_{r \ge 0}$.
- **`cascadeRun_closed_form_zero`, `cascadeRun_closed_form_succ`, `eraNext_closed_form_zero`, `eraNext_closed_form_succ` (`EraReturnMap.lean`)**:
  Derives the **exact closed-form Era-Return Map** across an entire zero-underflow era of arbitrary cascade length $r \ge 0$ (`B_r + minA ≤ d₀ < B_{r+1}`, `.D x₀ d₀ ≠ .D 0 1`):
  $$2x_{\mathrm{next}} = B_{r+1}(x_0, p) - d_0 - 2(1 - p), \qquad d_{\mathrm{next}} = \tau_{\mathrm{cas}}^{[r+1]}\!\bigl(\mathrm{turnInitD}(x_0, p)\bigr).$$
- **`eraNext_backward_reconstruction`, `eraNext_unique_preimage_of_r` (`EraReturnMap.lean`)**:
  Proves that every output Turnaround state `.D x₁ d₁` has **at most one** zero-underflow `eraNext` preimage `.D x₀ d₀` for each cascade depth $r \ge 0$ (`x₀` recovered uniquely via `tauCasIter_injective` + `turnInitD_injective`, `d₀` recovered arithmetically from $B_{r+1}(x_0, p) - 2x_1$).

### 16. Diagonalized `(dTilde, turnGap)` Coordinates, Harmless-Underflow Reset Parity, Two-Sided Separation & Exact Base-3 Poincaré–Gauss Eigenfunction (`DiagonalizedEra.lean`) — `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]`
- **`casOffset_add_two_eq_dTilde`, `dTilde_tauCas`, `dTilde_turnInitD`, `isCascadeState_iff_euclidean`, `isCascadeState_false_iff_turnGap_pos` (`DiagonalizedEra.lean`)**:
  Introduces shifted diagonal coordinate $\tilde{d} = d + 4 + 3(d \bmod 2) = \mathrm{casOffset}(d) + 2$ and turnaround gap $\Delta(x, d) = d + 2(d \bmod 2) - 2x$, proving:
  1. Pure ternary conjugacy $\widetilde{\tau_{\mathrm{cas}}(d)} = 3\tilde{d} + \theta(\mathrm{casBeta}(d))$;
  2. Parity-independent Turnaround seed $\widetilde{\mathrm{turnInitD}(u + p, p)} = 6u + 10 + \theta(2u + 1)$;
  3. Exact Turnaround characterization `IsCascadeState (.D x d) = false ↔ turnGap x d > 0`.
- **`eraNext_zero_underflow_zero_turnGap`, `eraNext_zero_underflow_succ_turnGap`, `drainBResets_eq_zero_of_ge_minA`, `drainB_parity_reset_law` (`DiagonalizedEra.lean`)**:
  Proves that across **every** zero-underflow era ($r = 0$ and $r + 1$, including the `.D 0 (2k+1)` shortcut), $\Delta(x_1, d_1) = B_r(x_0, d_0 \bmod 2) - d_0$ ($= 0$ for $r = 0$ when $d_0 < B_0$, and $= B_{r+1} - d_0 > 0$ via shifted index) with universal parity flip $d_1 \bmod 2 = 1 - d_0 \bmod 2$; and across **arbitrary harmless underflows**, proves $d' \bmod 2 = (d + b + \mathrm{drainBResets}(a, b)) \bmod 2$, explaining why each harmless reset flips turnaround parity by $+1 \pmod 2$.
- **`noUnderflowAt_turnaround_iff_turnGap`, `isDoesNotHalt_of_two_sided_fiber_separation`, `isDoesNotHalt_568_of_two_sided_fiber_separation` (`DiagonalizedEra.lean`)**:
  Unifies immediate Cascade underflows ($0 \le d_t - B_k < \mathrm{minA}$) and next-era Turnaround underflows ($0 < B_{r_t} - d_t \le \mathrm{turnReserveMinA}$) into a single **two-sided fiber separation criterion** ensuring unconditional non-halting for both `#623` and `#568`.
- **`base3GaussDenom_succ`, `base3Gauss_perron_frobenius_term`, `base3Gauss_perron_frobenius_sum` (`DiagonalizedEra.lean`)**:
  Resolves the exact projective limit of `eraNext` on $\rho = 2x / \mathrm{casOffset}(d) \in (0, 1]$: it is the **base-3 continued-fraction map** $G_3(\rho) = 3^{-(r+1)}(\rho^{-1} - \frac{3^{r+1}-1}{2})$, whose exact Perron–Frobenius invariant density is $f(\rho) = \frac{1}{(1 + \rho)(1 + 2\rho)\ln(3/2)}$, proved via exact rational telescoping over all branches $r \ge 0$ (`[214.4, ..., 43.6]` theoretical deciles vs `[217, ..., 44]` empirical across 1,000 eras).

### 17. Exact Era-Mass Telescoping, Rational Böttcher Conjugacy, Slope Semigroup Eigenvalue Irrationality & `AffRLE` Affine Ray Impossibility (`BottcherAndTelescoping.lean`) — `[LEAN-LEMMA]`
- **`two_casBase2X_telescoped`, `two_eraFiberBase_telescoped`, `eraNext_zero_underflow_zero_mass_eq`, `eraNext_zero_underflow_succ_mass_eq` (`BottcherAndTelescoping.lean`)**:
  Cancels the alternating signs of `deltaA` against the additive carries of `theta` across an entire cascade of arbitrary depth $k \ge 0$ via `2 * deltaA β + theta β = 2 * roundsL β`:
  $$2\,\mathrm{casBase2X}(k, d) + \tilde{d} + 4(k + 1) + 2\,\mathrm{casRoundsSum}(k, d) = 3\,\widetilde{\tau_{\mathrm{cas}}^{[k]}(d)},$$
  $$2\,B_k(u + p, p) + 2u + 12 + 2p + 4(k + 1) + 2\,\mathrm{eraRoundsSum}(u, p, k) = 3\,\widetilde{\tau_{\mathrm{cas}}^{[k]}\!\bigl(\mathrm{turnInitD}(u + p, p)\bigr)},$$
  yielding the **exact zero-underflow era mass conservation law** across every cascade depth $r \ge 0$ ($r = 0$ and $r + 1$):
  $$M(\mathrm{eraNext}(s_0)) = 2u + 2d_0 + 8 - 2p + 4(r + 1) + 2\,\mathrm{eraRoundsSum}(u, p, r).$$
- **`bottcherApprox_tauCas`, `bottcherApprox_step_diff`, `bottcherApprox_mono`, `bottcherApprox_strict_mono_parity` (`BottcherAndTelescoping.lean`)**:
  Constructs the exact division-free rational Böttcher conjugacy sequence $\Phi_m(d) = \widetilde{\tau_{\mathrm{cas}}^{[m]}(d)} / 3^m \in \mathbb{Q}$, proving $\Phi_m(\tau_{\mathrm{cas}}(d)) = 3\Phi_{m+1}(d)$, exact monotone step increments $\Phi_{m+1}(d) - \Phi_m(d) = \theta(\mathrm{casBeta}(\tau_{\mathrm{cas}}^{[m]}(d))) / 3^{m+1} \ge 0$, and **strict parity-sector injectivity/monotonicity** $d_1 < d_2 \land d_1 \equiv d_2 \pmod 2 \implies \Phi_m(d_1) < \Phi_m(d_2)$ for all $m \ge 0$.
- **`slopeMat_mod_three`, `slopeMat_det_pow3` (constructive), `slopeApply_sum_lt_pow3`, `slopeApply_mass_ge` (constructive), `slopeSemigroup_no_integer_eigenvalue` (`BottcherAndTelescoping.lean`)**:
  Formalizes the dominant projective linear semigroup generated by $M_{\mathrm{cas}} = \bigl(\begin{smallmatrix} -3 & 2 \\ 0 & 3 \end{smallmatrix}\bigr)$ and $M_{\mathrm{turn}} = \bigl(\begin{smallmatrix} -2 & 1 \\ 12 & 0 \end{smallmatrix}\bigr)$ on $(u, d) = (2x, d)$, proving $\det(M_w) = \pm 3^{|w|}$, $\mathrm{tr}(M_w) \not\equiv 0 \pmod 3$, preservation of $u + d < 3^{|w|} \cdot d_0$, non-decreasing mass $2u + d$, and **unconditional absence of integer eigenvalues** in the physical quadrant $u \ge 0, d > 0$.
- **`no_affine_ray_closed_evenNext` (`BottcherAndTelescoping.lean`)**:
  Proves unconditionally that **no 1-parameter `AffRLE` affine ray** $n \mapsto \mathrm{D}(an + x_0, cn + d_0)$ ($(a, c, x_0, d_0) \in \mathbb{N}^4$) is closed under `evenNext` (using $\sqrt{13} \notin \mathbb{Q}$ via $12a^2 + 2ac - c^2 \ne 0$ at exponential probes $n = 2 \cdot 3^k$ in the turnaround cone $2a < c$).

### 18. Exact `{-1, +1, +3}` Digit-Count Decomposition, Sharp `minA` Bounds, Finite-Union `AffRLE` Impossibility & 2D Straddling Cone Obstruction (`DigitCountAndAffRLE.lean`) — `[LEAN-LEMMA]`
- **`digits13_mem`, `evalDigits13_digits13`, `digits13_length`, `theta_eq_digit_counts`, `deltaA_eq_digit_counts`, `roundsL_eq_digit_counts` (`DigitCountAndAffRLE.lean`)**:
  Defines the exact canonical `{-1, +1, +3}` digit expansion `digits13 b` and digit-count functions `nPos1`, `nNeg1`, `nPos3`, `digitLen13`, proving $\mathrm{evalDigits13}(\mathrm{digits13}(b)) = b$, $|\mathrm{digits13}(b)| = \mathrm{digitLen13}(b)$, and exact linear decompositions:
  $$\theta(b) = 4\,n_{+1}(b) + 2\,n_{-1}(b), \qquad \mathrm{deltaA}(b) = n_{+3}(b) - n_{+1}(b) - n_{-1}(b), \qquad \mathrm{roundsL}(b) = n_{+1}(b) + n_{+3}(b).$$
- **`minA_le_pos1_add_neg1`, `two_minA_le_theta`, `digitLen13_pow3_sandwich`, `minA_le_of_pow3` (`DigitCountAndAffRLE.lean`)**:
  Proves $\mathrm{minA}(b) \le n_{+1}(b) + n_{-1}(b)$, the sharp universal bound $2\,\mathrm{minA}(b) \le \theta(b)$, the exact base-3 length sandwich $3^{L-1} < 2b \land 2b + 3 \le 3^{L+1}$ for $b \ge 1$ ($L = \mathrm{digitLen13}(b)$), and the parity-free sharp reserve bound $2b \le 3^m \implies \mathrm{digitLen13}(b) \le m \land \mathrm{minA}(b) \le m$.
- **`slopeSemigroup_no_parallel_vector`, `slopeApply_append`, `slopeApply_scale`, `validSlopeOrbit_scale` (`DigitCountAndAffRLE.lean`)**:
  Lifts `slopeSemigroup_no_integer_eigenvalue` via Gauss's Rational Root Lemma to prove that no nonempty word $w \in \{\mathrm{cas}, \mathrm{turn}\}^+$ admits a parallel vector (rational eigenvalue) along any `ValidSlopeOrbit` in the positive cone $u > 0, d > 0$.
- **`no_finite_union_affine_rays_closed_evenNext` (`DigitCountAndAffRLE.lean`)**:
  Proves unconditionally that **no nonempty finite union of 1-parameter affine rays** $n \mapsto .D(a_i n + x_{0,i}, c_i n + d_{0,i})$ (including arbitrary finite sets of exception points via $a_i = c_i = 0$) is forward-closed under `evenNext`, unconditionally ruling out the entire finite-union 1-parameter `AffRLE` invariant class for `#623` and `#568`.
- **`affineCone_straddling_contains_unbounded_halt1` (`DigitCountAndAffRLE.lean`)**:
  Proves unconditionally that **every 2-parameter affine lattice cone** $(m, n) \mapsto .D(a_1 m + a_2 n + x_0, c_1 m + c_2 n + d_0)$ straddling the diagonal $d = 2x$ ($c_1 < 2a_1$ and $2a_2 < c_2$) contains unboundedly many 1-step halting states (`evenNext (C.eval m n) = none`), ruling out all diagonal-straddling 2D affine lattice cones as non-halting invariants.
