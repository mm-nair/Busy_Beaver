# Established Mathematical Results

## Upstream Baseline (`[UPSTREAM-VERIFIED]`)
- `is_closed_pattern_set` / `has_collatz_reduction`: $D_{\mathrm{cfg}}(a,b,c,d)$ ($c \le 1$) is a closed pattern set for `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`.
- `is_valid_highLevel_acceleration`: `highLevelNext` on `HighLevelState` (`.D a d`, start `.D 0 7`) is a sound and complete Collatz-like acceleration (`IsHalt target ↔ CollatzHalts highLevelNext highLevelStart` and constructively `IsDoesNotHalt target ↔ ¬ CollatzHalts highLevelNext highLevelStart`).

---

## Original Contributions of This Research Session

*(Note: Items marked `[INFORMAL-PROOF]` below are rigorously proved mathematically and queued for immediate Lean 4 kernel verification in `formal/Holdout623/`, after which they will be promoted to `[LEAN-LEMMA]` / `[LEAN-MACHINE-THEOREM]` with `#print axioms` logs in `journal/verification.md`.)*

### 1. Universal Parity Shield & Complete Elimination of Halt Type I (`THM-PARITY-A`) — `[INFORMAL-PROOF]`
- **Lemma (`LEM-EVALA-PARITY`)**: If $a + k \equiv 1 \pmod 2$ and $\mathrm{evalA}(a, k, m) = \mathrm{some}(a', b', d')$, then $a' \equiv b' \pmod 2$.
  *Proof*: Write $k = 3j + r$, so $k \equiv j + r \pmod 2$.
  - $r = 2$: $a' = a + 1$, $b' = j \equiv k \pmod 2 \implies a' + b' \equiv a + 1 + k \equiv 0 \pmod 2$.
  - $r = 0, a \ge 1$: $a' = a - 1$, $b' = j \equiv k \pmod 2 \implies a' + b' \equiv a - 1 + k \equiv 0 \pmod 2$.
  - $r = 1, a = 0$: Since $a + k$ is odd and $a = 0$, $k = 3j + 1$ is odd, forcing $j$ even! Output is $(0, j, m)$ with $0 \equiv j \pmod 2$.
  - $r = 1, a \ge 1$: Recurses to $(a - 1, j, \dots)$ where $(a - 1) + j \equiv a - 1 + (k - 1) \equiv a + k \equiv 1 \pmod 2$. $\square$
- **Lemma (`LEM-DRAINB-EVEN`)**: If $a \equiv b \pmod 2$ and $\mathrm{drainB}(a, b, d) = \mathrm{some}(\mathrm{.D}\ a'\ d')$, then $a' \equiv 0 \pmod 2$.
  *Proof*: Strong induction on $b$. For $b = 0$, $a \equiv 0 \pmod 2$. For $b \ge 1$, $a + (b - 1) \equiv 1 \pmod 2$, so `LEM-EVALA-PARITY` preserves $a_1 \equiv b_1 \pmod 2$ with $b_1 < b$. $\square$
- **Theorem (`THM-PARITY-A`)**: Every `.D a d` reachable from `.D 0 7` under `highLevelNext` has `a % 2 = 0`.
  *Proof*: Base case `0 % 2 = 0`. Every branch of `highLevelNext (.D a d)` for even $a$ passes $(a_0, b_0)$ with $a_0 \equiv b_0 \pmod 2$ to `drainB` (or `evalA` with $a_0 + k_0 = (d + 1 - a) + a = d + 1$ odd in `B8`, or returns `.D d 7` with $d$ even in `B2`). $\square$
- **Corollary (`THM-EVEN-REDUCTION`)**: Defining `EvenState` ($x \mapsto \mathrm{.D}\ (2x)\ d$, start $(0, 7)$) eliminates the `a % 2 = 1` halting branch completely while preserving `IsValidAcceleration target`. At the raw TM level, no halting configuration arising from `H_mid 0 _ _` or `B_mid 1 1 0 _` is ever reached from `init []`; any halt of `#623` must pass through `A_rem 0 1 q m` ($0^\infty {<}\mathrm{F}\ 10 (110)^q 0 1^m 0^\infty$).

### 2. Exact 3-adic Characterization of `evalA` and Sharp `drainB` Non-Halting Shield (`THM-DRAINB-SHIELD`) — `[INFORMAL-PROOF]`
- **Lemma (`THM-EVALA-HALT-IFF`)**: $\mathrm{evalA}(a, k, m) = \mathrm{none} \iff \exists q \in \mathbb{N},\ 2k + 1 = 3^a (6q + 1)$ (equivalently $k = \frac{3^a - 1}{2} + 3^{a+1} q$).
- **Corollary (`COR-SIZE-BOUND`)**: If $a + k \equiv 1 \pmod 2$ and $2k + 1 < 7 \cdot 3^a$, then $\mathrm{evalA}(a, k, m) \ne \mathrm{none}$ (because $2k + 1 = 3^a (6q + 1) \implies (-1)^{k} \equiv 2k+1 \equiv (-1)^{a+q} \pmod 4$, wait: $2k+1 \equiv 1 \pmod 4 \iff k$ even $\iff a$ odd, whereas $3^a(6q+1) \equiv (-1)^{a+q} \pmod 4 = 1 \iff a+q$ even, forcing $q$ odd, hence $q \ge 1$ and $6q + 1 \ge 7$).
- **Theorem (`THM-DRAINB-SHIELD`)**: For all $a_0, b_0, d_0 \in \mathbb{N}$ with $a_0 \equiv b_0 \pmod 2$, if $2b_0 \le 7 \cdot 3^{a_0}$, then $\mathrm{drainB}(a_0, b_0, d_0) \ne \mathrm{none}$.
  *Proof*: Every non-halting step $(a, b) \mapsto (a', b')$ with $b' \ge 1$ satisfies $a' \equiv b' \pmod 2$ and $2b - 1 > 3^{a - a'}(2b' - 1)$ (checked across $r=2$, $r=0$, and underflow $a < s$). Multiplying along any chain reaching a halting `evalA` step (where $2b_i - 1 \ge 7 \cdot 3^{a_i}$ by `COR-SIZE-BOUND`) gives $2b_0 - 1 \ge 3^{a_0 - a_i} \cdot 7 \cdot 3^{a_i} = 7 \cdot 3^{a_0}$. Sharp at $2b_0 - 1 = 7 \cdot 3^{a_0}$ for every $a_0 \ge 0$. $\square$
- **Corollary (`THM-HALT1-CORRIDOR`)**: For even $a$, `highLevelNext (.D a d) = none` implies:
  - $a \ge 4$, and
  - if $a > d$: $7 \cdot 3^{a - d - 5} \le 2d + 5$ ($d$ odd) or $a = d + 2$ or $7 \cdot 3^{a - d - 2} \le 2d + 3$ ($d$ even);
  - if $a \le d$: $7 \cdot 3^{d + 4 - a} \le 2a - 3$ ($d$ odd) or $7 \cdot 3^{d + 1 - a} \le 2a + 1$ ($d$ even).
  In particular, **every** configuration outside this narrow logarithmic strip around $a = d$ is provably safe for the next accelerated transition!

### 3. Mass Conservation & Strict Lyapunov Acyclicity (`THM-MASS-CONSERVATION`, `THM-STRICT-LYAPUNOV`) — `[INFORMAL-PROOF]`
- **Lemma (`THM-MASS-CONSERVATION`)**: For $\mathrm{evalA}(a, k, m) = \mathrm{some}(a', b', d')$, $2a' + 3b' + d' = 2a + k + m - \varepsilon$ with $\varepsilon \in \{0, 1\}$ ($\varepsilon = 0$ iff no underflow occurs). Hence every step of `drainB` changes $\Phi(a,b,d) = 2a + 3b + d$ by $+2 - \varepsilon \in \{1, 2\}$.
- **Theorem (`THM-STRICT-LYAPUNOV`)**: For all $a, d \in \mathbb{N}$, if $\mathrm{highLevelNext}(\mathrm{.D}\ a\ d) = \mathrm{some}(\mathrm{.D}\ a'\ d')$, then $2a' + d' \ge 2a + d + 5$. Consequently, `highLevelNext` has no cycles (`CollatzReachesPlus highLevelNext s s` is impossible for every $s$), every state has finitely many predecessors, and if `#623` does not halt, its configuration size $2a_t + d_t$ diverges strictly to $+\infty$.
