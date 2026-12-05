# Promising Next Steps (For Subsequent Research Sessions)

Holdouts **#623** (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`), **#568** (`..._---1LC`), **#746** (`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`), and **#644** (`1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`) now have kernel-verified single-exit / sparse-portal reductions in `formal/Holdout623/`. In particular, for `#623` and `#568`, Halt Type I is unconditionally eliminated (`Parity.lean`, `StateInvariant.lean`), periodic loops are impossible (`Lyapunov.lean`), halting below mass $10^{100}$ is unconditionally excluded (`Cascade.lean`), and the inner transducer decouples skew-linearly outside the logarithmic strip (`Transducer.lean`).

Below are the strongest concrete mathematical directions to pursue next, ordered by leverage toward an unconditional proof of `IsDoesNotHalt`:

---

## 1. Era-Level Renormalization & Partial-Sum Avoidance (`CONJ-008`, `CONJ-011`)

By `evenNext_cascade_even_shift` and `evenNext_cascade_odd_shift` (`Transducer.lean`), as long as $2x - d$ remains above $\log_3(2d + 5)$, each cascade step transforms $d \mapsto \tau(d) = 3d + 2L(d + 2 + (d \bmod 2)) + c_{d \bmod 2}$ **independently of $x$**, while subtracting $\Delta(d) = \frac{\tau(d) - d - \text{const}}{2}$ from $x$:
- Collapse an entire cascade era of $r_k = \max\{r : 2x_k \ge \sum_{j=0}^{r-1} 2\Delta(\tau^j(d_k)) + d_{\text{thresh}}\}$ steps into a single era-return map $(x_k, d_k) \mapsto (x_{k+1}, d_{k+1})$ on the turnaround strip!
- Notice that `CONJ-008` (exact zero-underflow $U = 0$ for all $t \ge 1$, empirically $18,000 / 18,000$ steps with $\alpha_t \ge 75$ for $t \ge 10$) is **strictly sufficient** for `IsDoesNotHalt target` by `drainB_shift_a`!
- Specifically, underflow or Halt Type II at the end of era $k$ requires $2x_k$ to land within $O(\log d_{k, r})$ of a specific partial sum $\sum_{j=0}^{r-1} 2\Delta(\tau^j(d_k))$. Studying the 3-adic / 2-adic valuation or continued-fraction discrepancy of $\frac{2x_k}{\tau^r(d_k)}$ across consecutive eras is the sharpest direct route to `CONJ-008` / `CONJ-011`.

## 2. Formalizing the Era-Return Acceleration in Lean 4

Even before resolving `CONJ-008`, formalizing the multi-step cascade macro-transition $\mathrm{cascadeEra}(x, d)$ on `EvenState` (collapsing $r$ consecutive cascade steps into 1 macro-step whenever $2x$ exceeds the cumulative cascade threshold) would:
- Provide a certified **Gauss-era acceleration** (`IsValidAcceleration target eraStart eraEncode eraNext`) directly mirroring the continued-fraction dynamics studied in `experiments/gauss_diophantine_probe.py`.
- Enable much faster kernel `decide` horizon bounds (potentially pushing the certified Lean horizon from $10^{100}$ to $10^{1000}+$).

## 3. Extending the Cross-Cryptid Cascade Reductions (`Hardness.lean` Family)

Our `RelatedCryptids.lean` reductions on **#746** (fixing upstream's `- 6` to `- 4` in $\{4 \cdot 2^n - n - 4\}$) and **#644** (strengthening upstream's $2^{k+3}$ condition to the pure base-4 set $\{4 \cdot 4^{r+1} - r - 6\}$ and proving secondary `rem = 1` reloads are dead ends) suggest a uniform template for the remaining BB(6) *Shielded Single-Base Exponential Cascades* in `Hardness.lean`:
- **`#153`** (`1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD`): exact $d_j = b_j + 2$ portal theorem.
- **`#614`** (`1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB`): formalizing the `P_2(a, 0, 2)` turnaround shield.
- **`#693`** (`1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD`): diagonal-drain parity-hub reduction (structurally closest to `#623`'s Euclidean cascade!).

## 4. Non-Synchronous / Transducer-Aligned Prefix Invariants

While `FAIL-004` falsified *synchronous* LSB finite-automaton invariants on $(x, d)$ in bases $2, 3, 6$, notice that `drainB` consumes $2b - 1$ in base $3$ (`\lfloor \log_3 b \rfloor` digits) while $a$ changes by bounded steps $\pm 1$. An *asynchronous* (2-tape rational relation or pushdown) invariant comparing $a$ against $\log_3 b$ is not ruled out by `FAIL-004` — indeed, `THM-DRAINB-SHIELD` ($2b \le 7 \cdot 3^a$) is itself an asynchronous inequality between unary $a$ and base-3 length $\log_3 b$. Investigating whether reachability from `D(0, 7)` preserves a global convex-hull or tropical (piecewise-linear in $(\log_3 d, a)$) invariant at turnarounds remains open.
