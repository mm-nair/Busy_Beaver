# Failed Approaches, Counterexamples & Proved Obstructions

Documenting failed approaches, concrete counterexamples, and formally verified structural obstructions prevents circular exploration and clarifies why Holdout #623 resists standard Busy Beaver deciders.

---

## `FAIL-001` & `FAIL-006`: Pure Modular / Congruence & Profinite Invariants on `EvenState` (`[LEAN-LEMMA]` Obstruction)
- **Hypothesis (`CONJ-004`)**: Since parity `a % 2 = 0` eliminates Halt Type I, perhaps a finer congruence mod $M$ (or a 2D modular / $p$-adic residue partition $(x \bmod M_1,\ d \bmod M_2)$ for $2$-adic, $3$-adic, or mixed moduli $M_1, M_2 \ge 1$) separates the forward orbit or zero-underflow image of `evenNext` from halting targets.
- **Empirical Falsification (`FAIL-001`)**: Computed `(a mod M, d mod M)` over steps $5..5000$ of `.D 0 7` for $M \in \{2,3,4,5,6,7,8,9,10,12,16,18,24,27,32,36\}$: **100% of all even-$a$ residue pairs** are visited for every tested modulus $M$.
- **Unconditional Lean-Verified Obstruction (`FAIL-006`, `Valuation.lean`)**:
  - **`psi_surjective_mod`, `tauCas_surjective_mod`, `evenNext_surjective_mod2D`**:
    For **every** pair of moduli $M_1 \ge 1$, $M_2 \ge 1$ and **every** residue target $(r_1, r_2) \in \mathbb{N}^2$, there exists a zero-underflow cascade state $s_0 = \mathrm{.D}\ x\ d$ (`NoUnderflowAt s₀`) such that $\mathrm{evenNext}(s_0) = \mathrm{some}(\mathrm{.D}\ x'\ d')$ with $x' \equiv r_1 \pmod{M_1}$ and $d' \equiv r_2 \pmod{M_2}$.
  - *Mechanism*: Flipping the $i$-th digit in a $\{1, 3\}$-ternary word from `1` to `3` shifts $\psi$ by $2(3^{i+1} - 2)$ (`psi_evalWord13_flip_bit`). Writing $M_2 = 3^a Q$ with $\gcd(3, Q) = 1$ and choosing $P \ge 1$ with $3^P \equiv 1 \pmod Q$, digit flips at positions $i_s = (a + 1 + s)P$ shift $\psi$ by $2\delta \pmod{2M_2}$ where $\delta \equiv 1 \pmod Q$ and $\delta \equiv -2 \pmod{3^a}$, so $\gcd(\delta, M_2) = 1$ generates all same-parity $d'$-residues while cascade $x$-shift covariance (`evenNext_cascade_*_shift`) independently hits every $x' \bmod M_1$.
  - **Consequence**: No pure congruence, modular partition, or finite-index profinite open/closed invariant on `EvenState` can exclude halting configurations from the image of zero-underflow `evenNext`.

---

## `FAIL-002`: Uniformly Bounded Backward-Preimage Extinction on $\mathcal{H}_1$
- **Hypothesis (`CONJ-005`)**: Perhaps even-$a$ 1-step halting configurations (like `.D 2 2`, `.D 3 1`, `.D 5 10`) all have empty preimages or die out within uniformly bounded backward depth $k \le k_0$.
- **Experiment**: Forward/backward reachability scan on $[0, 200]^2$ and `[0] × [0..500]`.
- **Outcome**: Falsified. Starting even from $a_0 = 0$ (`x_0 = 0`):
  - `.D 0 12` and `.D 0 17` (`HighLevelState`) halt in 2 steps (`evenNext_halt_two_steps_witness` proves `.D 0 1` halts in 2 steps);
  - `.D 0 73` ($73 \equiv 1 \pmod 6$) halts in 6 steps;
  - `.D 0 8` and `.D 0 168` halt in 14 steps;
  - `.D 0 251` halts in 28 steps;
  - `.D 0 345` halts in 30 steps.
- **Refined Structural Clarification (`Underflow.lean` & `Valuation.lean`)**:
  While backward trees do not die out at a small uniform depth, `infinite_garden_of_eden_halting_sequence` proves infinitely many 1-step halting states have **zero** predecessors globally, and `evenNext_unique_predecessor_per_cone_of_lt` proves every state `.D x' d'` with $d' < 6x' + 6$ ($d' \ne 14$) has global in-degree $\le 2$ (at most 1 Cascade + at most 1 Turnaround predecessor), causing rapid Archimedean contraction of finite-box backward halting sets despite sparse arbitrarily deep branches.

---

## `FAIL-003`: Constant Linear Ratio Gap $|2x - d| \ge \delta (4x + d)$
- **Hypothesis (`CONJ-006`)**: Because no underflow occurs in steps $1..18000$ of `evenStart = .D 0 7`, perhaps $|2x - d| / (4x + d)$ stays bounded away from $0$.
- **Experiment**: Tracked $\min |2x - d| / (4x + d)$ over $18,000$ exact `evenNext` steps (`experiments/gauss_diophantine_probe.py`).
- **Outcome**: Falsified. $|2x - d| / (4x + d)$ approaches $0$ repeatedly, reaching $1.394 \times 10^{-5}$ at step $6901$.
- **Heuristic Interpretation**: Absence of halting/underflow along the orbit is consistent with a non-rigorous Borel–Cantelli heuristic (not a proved probability): the halting corridor width grows logarithmically ($\sim \log_3(4x+d) \propto t$, `highLevelNext_eq_none_corridor`) while $4x + d$ grows exponentially ($\sim 2^{0.3064 t}$). Any rigorous proof cannot rely on a uniform linear cone exclusion $|2x - d| \ge \delta (4x + d)$.

---

## `FAIL-004`: Memoryless Fixed-Window LSB $k$-Gram & Mod-6 Base-3 Digit-Sum Invariants
- **Hypothesis (`CONJ-009`)**: Perhaps fixed-width synchronous least-significant-digit windows of $(x_t, d_t)$ in base $2$, $3$, or $6$, or modular base-3 digit sums $(s_3(x_t) \bmod 6,\ s_3(d_t) \bmod 6)$, omit residue/digit patterns separating `evenStart` from $\mathcal{H}_1$.
- **Experiment**: `experiments/gauss_diophantine_probe.py` ($18,000$ exact steps) and digit-sum checks ($1,500$ steps) recorded:
  - 4-bit synchronous base-2 LSB pairs $(x_t \bmod 16,\ d_t \bmod 16)$: **$256 / 256$ ($100.0\%$) visited**.
  - 3-trit synchronous base-3 LSB pairs $(x_t \bmod 27,\ d_t \bmod 27)$: **$729 / 729$ ($100.0\%$) visited**.
  - 2-digit synchronous base-6 LSB pairs $(x_t \bmod 36,\ d_t \bmod 36)$: **$1286 / 1296$ ($99.2\%$) visited**.
  - Base-3 digit-sum pairs $(s_3(x_t) \bmod 6,\ s_3(d_t) \bmod 6)$: **$36 / 36$ ($100.0\%$) visited**.
- **Scope & Epistemic Boundary**: These finite-window and digit-sum checks falsify *memoryless fixed-window LSB $k$-gram invariants* at the tested lengths and *mod-6 base-3 digit-sum congruences*. **They do NOT exclude arbitrary synchronous finite automata**, which can maintain internal carry or prefix state across unbounded digit lengths (nor asynchronous/2-head transducers comparing unary $a$ against $\log_3 b$).

---

## `FAIL-005`: Bounded-Sublevel Polynomial Invariants (and Epistemic Scope on Algebraic Curves)
- **Hypothesis**: Perhaps $(x_t, d_t)$ lies in a bounded polynomial zero/sublevel set, or stays on one side of a homogeneous algebraic curve $P(x, d) = 0$ separating the orbit from $\mathcal{H}_1$.
- **Rigorously Ruled Out vs Open**:
  - *Proved (`evenNext_mass_strict_mono`)*: $4x_{t+1} + d_{t+1} \ge 4x_t + d_t + 5$, so $4x_t + d_t \to \infty$ strictly monotonically and $(x_t, d_t)$ escapes every bounded subset of $\mathbb{N}^2$ (ruling out any polynomial invariant with bounded non-negative zero/sublevel set).
  - *Empirical Observation Only (Not a Proof of Topological or Zariski Density)*: Over $18,000$ steps, the normalized coordinate $w_t = d_t / (4x_t + d_t) \in (0, 1)$ empirically matches the Gauss density $\rho(w) = \frac{1}{(1+w)\ln 2}$ across all ten decile bins within $\pm 0.0032$. **However, empirical agreement on a finite trajectory does NOT establish infinite topological density of $\{w_t\}$ in $(0, 1)$ or Zariski density of $\{(x_t, d_t)\}$ in $\mathbb{A}^2$.** General unbounded algebraic curve invariants therefore remain heuristically unlikely rather than rigorously excluded.

---

## `FAIL-007`: Direct Identification of `eraNext` with Euclidean Gauss Continued Fractions (`Era.lean`)
- **Hypothesis**: In Session 1, the empirical appearance of the Gauss density $\rho(w) = \frac{1}{(1+w)\ln 2}$ suggested that the Era-Return map `eraNext` might projectively equal the classical Euclidean Gauss continued-fraction map $u \mapsto \{1/u\}$ with integer quotient digits $k = \lfloor x/d \rfloor$ and heavy-tailed $\Theta(k^{-2})$ cylinder measures.
- **Exact Resolution (`Era.lean`)**:
  - In mass-shear coordinates $(M, d) = (4x + d, d)$, `evenNext_cascade_projective_bound` and `evenNext_turnaround_projective_bound` prove that single-step projective dynamics converge up to $O(\frac{\log M}{M})$ to the **2-branch ternary-Möbius map**
    $$F(w) = \begin{cases} 3w & \text{if } w \in (0, 1/3), \\ \frac{3(1-w)}{1+3w} & \text{if } w \in [1/3, 1), \end{cases}$$
    not the countable-branch Euclidean subtraction map!
  - Why did the Gauss measure $\frac{1}{1+w}$ appear empirically? Because `ternaryMobius_perron_frobenius_gauss` and `ternaryMobius_preserves_gauss_ratio` prove the exact Perron–Frobenius identity $\frac{1}{3}\rho(w/3) + \frac{6}{(3(1+w))^2}\rho(\frac{3-w}{3(1+w)}) = \rho(w)$ for $\rho(w) = \frac{1}{1+w}$!
  - Crucially, inducing on turnaround states (`eraBranch r y = 3^r \cdot \frac{3(1-y)}{1+3y}` on $(y_r, y_{r+1}]$ where $y_r = \frac{3^{r+1}-1}{3^{r+1}+3}$, `eraCylinder_gaussRatio_excess`) yields **exponentially decaying** cylinder Gauss factors $1 + \frac{4 \cdot 3^r}{(3^{r+1}+1)^2} = 1 + \Theta(3^{-r})$ (`eraCylinder_telescoping_limit_gap`), NOT $\Theta(r^{-2})$ Euclidean continued-fraction digits. Thus classical Euclidean continued-fraction convergent identities ($p_n q_{n-1} - p_{n-1} q_n = (-1)^n$) cannot be imported directly; any proof along the era dynamics must work with powers of $3$ and the ternary-Möbius semigroup $\langle \begin{pmatrix}3&0\\0&1\end{pmatrix}, \begin{pmatrix}-3&3\\3&1\end{pmatrix} \rangle \subset PGL_2(\mathbb{Q})$.

---

## `FAIL-008`: Arbitrary-Size Two-DFA Regular Closed Tape Language (`CTL`) Certificates (`[LEAN-MACHINE-THEOREM]` Obstruction) & MSB / Digit-Sum / Valuation Saturation
- **Hypothesis**: Even though pure modular invariants fail (`FAIL-006`), could a stateful Two-DFA regular closed tape language certificate (`BusyBeaver.CtlCert.ctlCheck M dL dR acc` for some finite state counts $(n_L, n_R) \in \mathbb{N}^2$) certify `IsDoesNotHalt target` or `IsDoesNotHalt target568` — especially given that `Sibling568.lean` already constructs a 22-state ($14 \times 8$) guarded Two-DFA bisimulation? Or could an MSB base-3 prefix automaton, a binary/ternary digit-sum automaton, or a 2-adic valuation cap on $x_t$ or $|2x_t - d_t|$ separate the orbit of `evenStart` from $\mathcal{H}_1$?
- **Unconditional Lean-Verified Obstruction (`GrowthAndAutomata.lean`)**:
  - **`halt1_dense_mod2D`**: Using the universal halting gadget $(3^{a+1}-1)/2$ prepended with arbitrary $3^v$ prefixes (`exists_halt_mod_pow3`) and prime-to-3 CRT lifting, for **every** modulus $M \ge 1$, **every** residue pair $(r_x, r_d) \in \mathbb{N}^2$, and **every** threshold $N \in \mathbb{N}$, there exist $x \ge N$ and $d \ge N$ such that $x \equiv r_x \pmod M$, $d \equiv r_d \pmod M$, and `evenNext (.D x d) = none`.
  - **`ctlCheck_target_eq_false` & `ctlCheck_target568_eq_false`**: For **every** finite left/right DFA size $(n_L, n_R) \in \mathbb{N}^2$ (`[NeZero nL] [NeZero nR]`), transition tables `dL`, `dR`, and accepted tuple list `acc`, `CtlCert.ctlCheck target dL dR acc = false` and `CtlCert.ctlCheck target568 dL dR acc = false`.
  - *Why the 22-state guarded Two-DFA in `Sibling568.lean` succeeded while `ctlCheck` is impossible*: Any valid non-halting `eraNext` trajectory reaches configurations `.D x_t d_t` with both $x_t \ge n_R$ and $d_t \ge n_R$ (`orbit_reaches_large_both_of_nonhalt`). Pumping both `dR(·, 1)^[d]` and `dR⁴(·, 0101)^[x]` past transient length $n_R$ by their period product $P_x P_d$ lands on a 1-step halting state `.D x_h d_h` (`halt1_dense_mod2D`) with identical `(readBlank dL, D, 1, readBlank dR)` acceptance tuple, contradicting `CtlCert.closureOk` which forbids `(F, 0) → HALT`.
- **Empirical Saturation of Stateful MSB, Digit-Sum, and Valuation Candidates (`experiments/automata_and_basin_probe.py`, `experiments/msb_and_close_approach_probe.py`)**:
  - Over `4,000` exact `evenNext` steps (`1,200` eras) from `evenStart = .D 0 7`:
    - Top-$k$ MSB base-3 prefix pairs $(\mathrm{MSB}_k(2x_t), \mathrm{MSB}_k(d_t))$ visit `8/8` ($k=1$), `72/72` (`100%` for $k=2$, including all `6/6` diagonal prefixes), and `623/648` ($k=3$).
    - Joint digit-sum congruences visit `36/36` of $(\mathrm{popcount}_2(x_t) \bmod 6, \mathrm{popcount}_2(d_t) \bmod 6)$ and `81/81` of $(s_3(x_t) \bmod 9, s_3(d_t) \bmod 9)$.
    - 2-adic valuations span $v_2(x_t) \in [0..10]$ and $v_2(|2x_t - d_t|) \in [0..12]$, and 2-step era cascade-length pairs $(r_t, r_{t+1}) \in \{0,1,2\}^2$ visit all `9/9` pairs.
  - *Scope*: Any invariant separating `evenStart` from the halting basin must be **relational / non-regular** (capable of comparing magnitudes or multi-scale carry coupling between $2x$ and $d$, unlike independent regular languages on $x$ and $d$).

---

## `FAIL-009`: Coupled Synchronous Base-3 Regular Languages (Myhill–Nerode $9^p$ Blowup) & Unconditional Universal Horizon Survival
- **Hypothesis**: Even though independent left/right DFAs (`Two-DFA` CTL) fail (`FAIL-008`), in division-free pure base-3 coordinates $(a, d) = (2x, d)$ (`highLevelNext_even_pure_base3`) `#623` involves zero divisions or multiplications by $2$. Could a **coupled synchronous base-3 DFA** reading joint `(trit(a), trit(d))` pairs (MSB-first or LSB-first) recognize the non-halting basin $\mathrm{EvenState} \setminus \mathcal{B}_\infty$ or a forward-closed subset containing $(0, 7)$? Alternatively, could *every* trajectory that survives $N$ steps (`N \approx 30`) survive forever unconditionally?
- **Empirical Falsification (`experiments/backward_tree_and_psi_probe.py`, `experiments/base3_orbit_and_dfa_probe.py`, `experiments/small_seed_survival_and_dfa_probe.py`)**:
  1. **Exact Myhill–Nerode Rank Blowup ($9^p$)**: Computing exact suffix equivalence classes of $\mathrm{EvenState} \setminus \mathcal{B}_\infty$ over MSB-first base-3 `(trit(a), trit(d))` words up to $M \le 6000$ yields **`9/9` distinct classes at prefix depth $p = 1$, `81/81` at $p = 2$, and `713/729` at $p = 3$** (limited only by the finite mass window $M \le 6000$). Every prefix distinguishes halting suffix offsets because an era of length $r$ stretches base-3 cylinders by $3^{r+1}$ and shifts $a_{\text{next}} = d_0 - \frac{3^{r+1}-1}{2}a_0 + E_a$.
  2. **Orbit Substring Pumping Halts**: Pumping single base-3 trits inside actual orbit states $(2x_t, d_t)$ produces states that halt within $\le 25$ steps, and LSB/MSB $k$-trit projections of the 4,000-step orbit overlap `100%` of tested halting projections (`81/81` LSB 2-trit, `24/24` MSB 2-trit).
  3. **Late-Halting Small Seeds (`M_0 \le 800`)**: Exhaustive simulation of all `80,601` initial states with $M_0 \le 800$ finds `2,028` halting seeds up to step `38` (e.g., `.D 82 325` halts at step `38`, `.D 0 345` at step `30`), falsifying small-horizon universal survival without mass/ratio hypotheses (though `0 / 78,573` halt in steps `39..120`).
- **Scope**: While $\mathrm{EvenState} \setminus \mathcal{B}_\infty$ itself has full $9^p$ Nerode growth (not regular), we avoid overclaiming that *every* smaller sub-invariant is excluded by finite Nerode sampling alone; however, pumping orbit trits confirms that any successful invariant must track multi-scale magnitude / counter reserves rather than synchronous finite-state regular patterns.

---

## `FAIL-010`: Signed Ternary `{-1, +1, +3}` Mahler Digit-Count Congruences & `AffRLE` Affine Ray Invariants
- **Hypothesis**: Even though standard base-2/base-3 digit sums saturate (`FAIL-004`, `FAIL-008`), `drainB` operates natively in the odd redundant digit alphabet `{-1, +1, +3}` via $\beta = \mathrm{evalWord13}(w)$. Could a linear congruence on the `{-1, +1, +3}` digit counts $(c_{-1}, c_{+1}, c_{+3})$ of $\beta_t$, or a 1-parameter `AffRLE` affine ray family `.D (a * t + x₀) (c * t + d₀)`, separate the forward orbit of `(0, 7)` from $\mathcal{H}_1$?
- **Empirical Falsification (`experiments/mahler_and_nonregular_invariants_probe.py`)**:
  - Over `1,000` eras of `(0, 7)`, the signed digit-count congruences $(c_{-1} \bmod m, c_{+1} \bmod m, c_{+3} \bmod m)$ saturate all parity-admissible classes for small moduli ($m \in \{2, 3, 4, 5\}$) and equidistribute across Eras `15..999`.
  - No non-degenerate 1-parameter affine ray `.D (a * t + x₀) (c * t + d₀)` is closed under `evenNext` or `eraNext`: `tauCas` scales $d$ by $3$ while Turnaround exchanges $(x, d) \mapsto (\approx (d - 2x)/2, \approx 6x)$, rotating every fixed-slope ray across `eraFiberBase` thresholds.

---

## `FAIL-011`: Deep Zero-Underflow Halting vs Harmless-Underflow Survival on the `(0, 2k+1) -> (k, 14)` Blank-Left-Tape Family
- **Hypothesis**: Perhaps *every* trajectory entering the `(k, 14)` post-Era-0 line with $k \ge 3$ and surviving the first ~5 eras without underflow never halts, OR conversely perhaps any underflow after Era 1 forces eventual halting.
- **Exact Counterexamples (`experiments/line14_and_danger_zone_probe.py`, `experiments/halting_trajectory_anatomy_probe.py`)**:
  - Scanning `(0, 2k + 1)` for `k = 0..5000` through `80` eras:
    1. **21 seeds halt**, including **late pure zero-underflow halts**: `k = 172` (`(0, 345)`) executes **16 consecutive zero-underflow eras** reaching $d_{16} = 109{,}591$, lands at $B_0(x_{16}, p_{16}) - d_{16} = 4$, transitions to $(41100, 82202)$ with $\Delta_{17} = 4 \implies \alpha = 3 < \mathrm{minA} = 11$, and halts at Era `17` (`r = 0`). Similarly `k = 125` and `k = 585` halt after long pure zero-underflow prefixes, while all 21 halting seeds in `k = 0..5000` halt by Era $\le 18$ (`0` halts in Eras `21..80`).
    2. **Genuine Harmless-Underflow Survivors**: Three seeds (`k = 140, 314, 779`) experience genuine **harmless underflows at Era 6** (`drainBResets > 0`, flipping turnaround parity in accordance with `drainB_parity_reset_law`), enter the safe logarithmic recovery cone (`post_underflow_multi_step_safe_tower`), and **survive all 80 eras** without halting.
- **Consequence**: Any sound non-halting proof for `k = 3` (`(0, 7)`) must distinguish `k = 3` from `k = 4, 8, 125, 172, 585` (e.g., by explicitly stepping past the low-altitude transient window $t < N_0$ where $M_{N_0}$ vastly exceeds $\log_3 M_{N_0}$, and must not falsely assume harmless underflows imply halting).

---

## `FAIL-012`: Asymptotic Tail Congruence & Symbolic Itinerary Restrictions (`t >= 15`)
- **Hypothesis**: Even if Steps `0..14` mix residues, perhaps in the high-altitude tail (`Era 15..999`) the orbit of `(0, 7)` enters a proper congruence sublattice mod $m$ or avoids certain finite era-length symbolic blocks $(r_t, \dots, r_{t+L-1})$.
- **Empirical Falsification (`experiments/bottcher_and_structural_separation_probe.py`, `experiments/symbolic_itinerary_and_gap_probe.py`)**:
  - Across Eras `15..999` of `(0, 7)`:
    - `x_t mod m` and `d_t mod m` hit **100% of all `m` residues** for **every** $m \in [2..64]$;
    - Joint 2D pairs `(x_t mod m, d_t mod m)` hit **100% of all $m^2$ pairs** for **every** $m \in [2..12]$;
    - Symbolic cascade-length blocks visit all `100%` of low-order words `{0, 1, 2}^L` ($L \le 3$) with empirical frequencies matching the **base-3 Poincaré–Gauss eigenfunction** $f(\rho) = \frac{1}{(1+\rho)(1+2\rho)\ln(3/2)}$ (`DiagonalizedEra.lean`).
