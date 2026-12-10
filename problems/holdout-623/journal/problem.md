# Mathematical Specification of BB(6) Holdout #623

## 1. Machine Identity and Raw Semantics

- **Standard RLE string**: `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`
- **Upstream Cryptids seed ID**: `133227` (holdout #623)
- **Known regular-language partner**: `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC` (seed `127966`, holdout #568; proven equivalent in `busycoq` `verify/Eqv_RegularPairs.v` `Module TM106`)
- **Upstream Lean module**: `BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean` at commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df`

### Transition Table

| State | Read `0` | Read `1` |
|---|---|---|
| `A` (`0`) | `1RB` | `0LE` |
| `B` (`1`) | `0RC` | `1RC` |
| `C` (`2`) | `0RD` | `1LA` |
| `D` (`3`) | `1LD` | `0LA` |
| `E` (`4`) | `1LF` | `1LC` |
| `F` (`5`) | `---` (HALT) | `0LA` |

The blank tape initial configuration is `init [] = 0^∞ [0]_A 0^∞`. The unique undefined transition is `(F, 0)`.

---

## 2. Parameterized Tape Configurations (`[UPSTREAM-VERIFIED]`)

Upstream `M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean` defines four parameterized configuration families:

1. **Primary closed family ($c \in \{0, 1\}$)**:
   $$D_{\mathrm{cfg}}(a, b, c, d) := 0^\infty \ \mathrm{D}{>} \ (10)^a \ (110)^b \ 0^c \ 1^d \ 0^\infty$$
   From `init []`, the machine reaches $D_{\mathrm{cfg}}(0, 0, 0, 4)$ in positive steps (`init_reaches_D`), and `is_closed_pattern_set` establishes that $\{D_{\mathrm{cfg}}(a,b,c,d) : c \le 1\}$ is closed under positive-step execution up to halting. Note the tape degeneracies when $c = 0$:
   - $D_{\mathrm{cfg}}(a, b, 0, 0) = D_{\mathrm{cfg}}(a, b, 1, 0)$
   - $D_{\mathrm{cfg}}(a, b, 0, 2) = D_{\mathrm{cfg}}(a, b+1, 1, 0)$

2. **Intermediate configurations**:
   - $H_{\mathrm{mid}}(a, b, m) := 0^\infty \ (01)^a \ 1 \ (111)^b \ 0 \ \mathrm{D}{>} \ 1^m \ 0^\infty$
   - $B_{\mathrm{mid}}(a, k, b, d) := 0^\infty \ (01)^a \ 1^k \ \mathrm{B}{>} \ 00 \ (110)^b \ 0 \ 1^d \ 0^\infty$
   - $A_{\mathrm{rem}}(a, k, q, m) := 0^\infty \ (01)^a \ 1^k \ {<}\mathrm{A} \ (110)^q \ 0 \ 1^m \ 0^\infty$

3. **Three-parameter family & Poincaré section**:
   - $D_3(a, b, d) := D_{\mathrm{cfg}}(a + 1, b, 1, d) = 0^\infty \ \mathrm{D}{>} \ (10)^{a+1} \ (110)^b \ 0 \ 1^d \ 0^\infty$
   - $D(a, d) := D_3(a, 0, d) = D_{\mathrm{cfg}}(a + 1, 0, 1, d) = 0^\infty \ \mathrm{D}{>} \ (10)^{a+1} \ 0 \ 1^d \ 0^\infty$ (`HighLevelState.D a d`)

At raw step 66 from the blank tape, the machine reaches `highLevelStart = .D 0 7` ($0^\infty \ \mathrm{D}{>} \ 10 \ 0 \ 1^7 \ 0^\infty$).

---

## 3. Certified High-Level Accelerated Transition System (`[UPSTREAM-VERIFIED]`)

Upstream proves `is_valid_highLevel_acceleration : IsValidAcceleration target highLevelStart highLevelEncode highLevelNext`, yielding the constructive equivalence:
$$\mathrm{IsDoesNotHalt}\ \mathrm{target} \iff \neg\,\mathrm{CollatzHalts}\ \mathrm{highLevelNext}\ (\mathrm{.D}\ 0\ 7).$$

### 3.1 Auxiliary map `evalA : ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)`
Writing $k = 3j + r$ with $j = \lfloor k/3 \rfloor$ and $r = k \bmod 3 \in \{0, 1, 2\}$:
$$\mathrm{evalA}(a, 3j+r, m) = \begin{cases}
  \mathrm{some}(a+1, j, m) & \text{if } r = 2, \\
  \mathrm{none} & \text{if } r = 0 \text{ and } a = 0 \quad \text{(Halt Type II: via } A_{\mathrm{rem}}(0, 1, j, m)\text{)}, \\
  \mathrm{some}(a-1, j, m+2) & \text{if } r = 0 \text{ and } a \ge 1, \\
  \mathrm{some}(0, j, m) & \text{if } r = 1 \text{ and } a = 0 \quad \text{(underflow)}, \\
  \mathrm{evalA}(a-1, j, m + 2j + 3) & \text{if } r = 1 \text{ and } a \ge 1.
\end{cases}$$

### 3.2 Block-draining loop `drainB : ℕ → ℕ → ℕ → Option HighLevelState`
$$\mathrm{drainB}(a, b, d) = \begin{cases}
  \mathrm{some}(\mathrm{.D}\ a\ d) & \text{if } b = 0, \\
  \mathrm{none} & \text{if } b \ge 1 \text{ and } \mathrm{evalA}(a, b-1, d+2b+3) = \mathrm{none}, \\
  \mathrm{drainB}(a', b', d') & \text{if } b \ge 1 \text{ and } \mathrm{evalA}(a, b-1, d+2b+3) = \mathrm{some}(a', b', d').
\end{cases}$$
(Note: upstream includes the guard `if p.2.1 < b` for structural termination; since `evalA_b_le` proves $b' \le \lfloor (b-1)/3 \rfloor < b$, the `else none` branch is dead code.)

### 3.3 Poincaré map `highLevelNext : HighLevelState → Option HighLevelState`
For $s = \mathrm{.D}\ a\ d$, the branches (in priority order) are:
- **B1** ($a = 0$, $d$ odd): $\mathrm{drainB}(d + 1, 2, 2)$ (note: evaluates in closed form to $\mathrm{some}(\mathrm{.D}\ (d-1)\ 14)$).
- **B2** ($a = 0$, $d$ even): $\mathrm{some}(\mathrm{.D}\ d\ 7)$.
- **B3** ($a \ge 1$, $d$ odd, $a \ge d + 5$): $\mathrm{drainB}(a - d - 5, d + 3, 5)$.
- **B4** ($a \ge 1$, $d$ even, $a \ge d + 3$): $\mathrm{drainB}(a - d - 2, d + 2, 2)$.
- **B5 / Halt Type I** ($a$ odd, $1 \le a \le d + 2 + (d \bmod 2)$): $\mathrm{none}$ (corresponds to $B_{\mathrm{mid}}(1,1,0,d)$ when $a=1$ and $H_{\mathrm{mid}}(0, b, m)$ with $m \ne 2$ when $a \ge 3$ odd).
- **B6** ($a$ even, $a \ge 2$, $a = d + 2$, hence $d$ even): $\mathrm{drainB}(0, a, 2)$.
- **B7** ($a$ even, $d$ odd, $2 \le a \le d + 3$): $\mathrm{drainB}(d + 4 - a, a - 1, 3)$.
- **B8** ($a$ even, $d$ even, $2 \le a \le d$): $\mathrm{evalA}(d + 1 - a, a, 2a + 5) \gg\!= \mathrm{drainB}$.

### 3.4 Canonical 5-Branch `EvenState` Reduction (`[LEAN-MACHINE-THEOREM]`, `Parity.lean`)
Because every state reachable from `.D 0 7` satisfies `a % 2 = 0` (`highLevel_reachable_a_even`), we quotient onto `EvenState.D x d` (representing `HighLevelState.D (2 * x) d`, initial state `evenStart = .D 0 7`), completely eliminating Halt Type I (`B5`), collapsing `B1` (`drainB (d + 1) 2 2 = some (.D (d - 1) 14)`), and absorbing `B6` (`2x = d + 2`) into `B4`. The resulting certified acceleration `evenNext` (`evenNext_eq_exec`) has a clean 5-branch form:
$$\mathrm{evenNext}(x, d) = \begin{cases}
  \mathrm{some}(d/2,\ 7) & \text{if } x = 0,\ d \text{ even}, \\
  \mathrm{some}((d-1)/2,\ 14) & \text{if } x = 0,\ d \text{ odd}, \\
  \mathrm{evenOfHigh}(\mathrm{drainB}(2x - d - 2,\ d + 2,\ 2)) & \text{if } x \ge 1,\ d \text{ even},\ 2x \ge d + 2, \\
  \mathrm{evenOfHigh}(\mathrm{drainB}(2x - d - 5,\ d + 3,\ 5)) & \text{if } x \ge 1,\ d \text{ odd},\ 2x \ge d + 4, \\
  \mathrm{evenOfHigh}(\mathrm{evalA}(d + 1 - 2x,\ 2x,\ 4x + 5) \gg\!= \mathrm{drainB}) & \text{if } x \ge 1,\ d \text{ even},\ 2x \le d, \\
  \mathrm{evenOfHigh}(\mathrm{drainB}(d + 4 - 2x,\ 2x - 1,\ 3)) & \text{if } x \ge 1,\ d \text{ odd},\ 2x \le d + 3.
\end{cases}$$
Furthermore, in `Sibling568.lean`, we prove via a 22-state guarded two-DFA invariant (`isDoesNotHalt_568_iff_623`) that Holdout #568 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`) enters the **exact same** `EvenState` trajectory at `D(3, 14)` (`x = 3, d = 14`) and therefore shares the identical `evenNext` accelerated dynamics (`is_valid_even_acceleration_568`).

---

## 4. Skew-Linear Transducer Structure (`[LEAN-LEMMA]`, `Transducer.lean`)

Away from the logarithmic boundary $2b > 3^{a+1}$, `drainB(a, b, d)` decouples completely into an affine translation in $d$ and an $a$-independent 1-variable ternary transducer $\psi(b)$:
1. **Universal $d$-Translation Covariance (`drainB_d_add`, `drainB_eq_none_iff_zero`)**: For *all* $(a, b, d_1, d_2) \in \mathbb{N}^4$ (including halting and underflow regimes), `drainB a b (d₁ + d₂)` shifts the output `d'` of `drainB a b d₁` by `+ d₂`, and `drainB a b d = none ↔ drainB a b 0 = none`.
2. **Autonomous $a$-Shift Decomposition (`drainB_shift_a`)**: Whenever $a \equiv b \pmod 2$ and $2b \le 3^{a+1}$, there exist unique $a', d' \in \mathbb{N}$ (determined by `(a, b, d)` with $d'$ independent of $s$) such that for **every** $s \in \mathbb{N}$:
   $$\mathrm{drainB}(a + s,\ b,\ d) = \mathrm{some}(\mathrm{.D}\ (a' + s)\ d'), \quad 2a' + d' = 2a + 3b + d + 2L(b), \quad a' \equiv 0 \pmod 2,\quad d' \equiv b + d \pmod 2.$$
   Consequently:
   - During **cascade steps** ($2x \ge d + 2$ or $2x \ge d + 4$ outside the logarithmic strip), $d \mapsto d'$ evolves as an **autonomous 1-variable recurrence** independent of $x$, preserving $d \bmod 2$ (`evenNext_cascade_even_shift`, `evenNext_cascade_odd_shift`).
   - During **turnaround steps** ($2x \le d$ or $2x \le d + 3$ outside the logarithmic strip), $d'$ depends only on $(x, d \bmod 2)$ and **flips** $d \bmod 2$ (`evenNext_turnaround_even_shift`, `evenNext_turnaround_odd_shift`).

---

## 5. Halting Routes and the Core Mathematical Obstacle

1. **Halt Type I (`B5`, odd $a < d + 3$)**: Completely eliminated (`[LEAN-MACHINE-THEOREM]`, `highLevel_reachable_a_even`, `reachable_H_odd`, `isDoesNotHalt_target_iff_forall_odd_A_rem`). Note that upstream `cryptids` stated this only heuristically in `Hardness.lean` (`756/756 entries`) without formal proof; we prove it unconditionally at both the 6-family `State` level and `HighLevelState` level.
2. **Halt Type II (`evalA` hitting $a_t = 0, r_t = 0$, i.e. $A_{\mathrm{rem}}(0, 1, q, m) \to 0^\infty {<}\mathrm{F}\ 10 (110)^q 0 1^m 0^\infty$)**:
   - This is the **sole genuine halting mechanism** reachable in principle on `EvenState`.
   - Even-$a$ halting configurations exist (`evenNext (.D 2 2) = none`; `.D 0 1` in `EvenState` halts in 2 steps; in `HighLevelState`, `.D 0 12` halts in 2 steps, `.D 0 8` in 14 steps, `.D 0 345` in 30 steps), while infinitely many 1-step halting states have empty preimage (`infinite_garden_of_eden_halting_sequence`, `Underflow.lean`).
   - By `THM-DRAINB-SHIELD` (`drainB_ne_none_of_shield`) and `THM-HALT1-CORRIDOR` (`highLevelNext_eq_none_corridor`), a 1-step halt from `.D (2x) d` can ONLY occur inside the narrow logarithmic diagonal corridor:
     $$-4 - \log_3\!\left(\frac{4x+1}{7}\right) \le 2x - d \le 5 + \log_3\!\left(\frac{2d+5}{7}\right).$$
   - Furthermore, zero-underflow is **not necessary** for survival (`drainB_harmlessB`, `isDoesNotHalt_of_invariant_allowing_underflow`): whenever a harmless underflow occurs, the output is crushed into $6x_1 + 6 \le d_1$ (`drainBEven_post_underflow_safe`), preventing both halting and consecutive underflows (`evenNext_no_consecutive_underflows`).
   - Projectively, in mass-shear coordinates $(M, d) = (4x + d, d)$ with $w = d / M \in (0, 1)$, single steps converge up to $O(\frac{\log M}{M})$ (`evenNext_cascade_projective_bound`, `evenNext_turnaround_projective_bound`, `Era.lean`) to the **2-branch ternary-Möbius map** $F(w) = 3w$ ($w < 1/3$) vs $\frac{3(1-w)}{1+3w}$ ($w \ge 1/3$), which preserves the Gauss density $\rho(w) = \frac{1}{(1+w)\ln 2}$ (`ternaryMobius_perron_frobenius_gauss`) while inducing era cylinders (`eraNext`) with **exponential** $\Theta(3^{-r})$ decay (`eraCylinder_gaussRatio_excess`) rather than Euclidean $\Theta(r^{-2})$ continued-fraction digits.
   - **Core Open Question**: Certify unconditionally that the deterministic orbit from `evenStart = .D 0 7` never enters $\mathcal{H}_1$ despite universal 2D modular surjectivity (`evenNext_surjective_mod2D`, `FAIL-006`) and empirical fixed-window LSB mixing (`FAIL-004`).
