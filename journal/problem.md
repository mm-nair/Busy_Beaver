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

---

## 4. Halting Routes and the Core Mathematical Obstacle

1. **Halt Type I (`B5`, odd $a < d + 3$)**: Completely eliminated by `THM-PARITY-A` (every reachable `.D a d` from `.D 0 7` has even $a$). Note that upstream `cryptids` stated this only heuristically in `Hardness.lean` (`756/756 entries`) without a formal proof; we prove it unconditionally and verify it in Lean 4.
2. **Halt Type II (`evalA` hitting $a_t = 0, r_t = 0$, i.e. $A_{\mathrm{rem}}(0, 1, q, m) \to 0^\infty {<}\mathrm{F}\ 10 (110)^q 0 1^m 0^\infty$)**:
   - This is the **sole genuine halting mechanism** reachable in principle on even-$a$ configurations.
   - Indeed, even-$a$ halting configurations DO exist (e.g., `.D 4 2` halts in 1 step; `.D 0 12` halts in 2 steps; `.D 0 8` halts in 14 steps; `.D 0 345` halts in 30 steps).
   - By `THM-DRAINB-SHIELD` and `THM-HALT1-CORRIDOR`, a 1-step halt from `.D a d` ($a$ even) can ONLY occur inside the narrow logarithmic diagonal corridor:
     $$-4 - \log_3\!\left(\frac{2a+1}{7}\right) \le a - d \le 5 + \log_3\!\left(\frac{2d+5}{7}\right).$$
   - Meanwhile, away from underflow, `highLevelNext` acts as a perturbed Euclidean-cascade map:
     $$(a, d) \mapsto \begin{cases} (a - d + O(\log d),\ 3d + O(\log d)) & \text{if } a > d, \\ (d - a + O(\log a),\ 3a + O(\log a)) & \text{if } a \le d, \end{cases}$$
     causing $2a + d$ to grow strictly (`THM-STRICT-LYAPUNOV`: $M(s') \ge M(s) + 5$) and exponentially ($\sim 2^{0.307 t}$), while mixing $(a \bmod M, d \bmod M)$ across all even-$a$ residue classes (`FAIL-MOD-RESIDUE`).
   - **Core Open Question**: Does the specific trajectory starting at `.D 0 7` ever enter the logarithmic halting subset $\mathcal{H}_1$, and if not, what global non-periodic structure (or alternative characterization) certifies non-intersection?
