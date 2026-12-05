# Mathematical Investigation of BB(6) Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`)

> **Research Status Summary**: **Holdout #623 remains OPEN** (`IsDoesNotHalt` / `IsHalt` from the blank tape is not yet unconditionally resolved). This repository contains a reproducible Nix + Lean 4 (`v4.35.0-rc4`) formalization (`formal/Holdout623/`, 43 audited theorems, zero `sorry`, zero `native_decide`, replay-checked with `leanchecker --fresh`) and computational testbed (`experiments/`) that proves the complete parity shield, reduces the dynamics to a canonical 5-branch single-exit system, establishes a skew-linear transducer decomposition, proves full halting equivalence and acceleration for sibling **Holdout #568**, excludes halting below mass $10^{100}$ in Lean (and $10^{1661}$ in exact arithmetic), and establishes exact exponential halting-target theorems for sibling cascade **Holdouts #746 and #644**.

---

## 1. What Was Already Known (`[UPSTREAM-VERIFIED]`)

- **Upstream `google-deepmind/cryptids`** (pinned unmodified at commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df` in `upstream/cryptids/`):
  - `BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean` proves `IsClosedPatternSet` on $D_{\mathrm{cfg}}(a,b,c,d)$ ($c \le 1$) and `IsValidAcceleration` for both the 6-family `State` map `next` and the 2-counter Poincaré section `HighLevelState.D a d` (`highLevelStart = .D 0 7`, transition `highLevelNext`).
  - `BusyBeaver/BB6/HardnessEvidence.lean` proves 1-step halting witnesses on odd $a < d + 3$ (`.D 1 0` and `.D (2k+1) d`).
  - `BusyBeaver/BB6/Hardness.lean` notes *heuristically* from simulation ($1.5 \times 10^{72}$ visits, $756/756$ turnarounds) that entries into $H_{\mathrm{mid}}$ have odd $a_H$, and notes that sibling **Holdout #568** (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`) was *"excluded while proof work continues"*. Upstream did **not** formally prove the parity shield in Lean, nor formalize `#568`, nor prove the exponential halting target sets stated heuristically for sibling cascade holdouts `#746` and `#644`.
- **Community `ccz181078/busycoq`** (`verify/Eqv_RegularPairs.v`, `Module TM106`):
  - Proved in Rocq via a 74-state regular-language DFA that `#623` and `#568` are halting-equivalent on the blank tape because head `F` scanning `1` always has `0` to its left.

---

## 2. What Was Independently Discovered in This Investigation

1. **Complete Elimination of Halt Type I & Canonical 5-Branch Reduction**:
   Every reachable `HighLevelState.D a d` from `.D 0 7` has even $a$, and at the 6-family `State` level every reachable `H a b m` has odd $a$, leaving `A_pos 0 0 (2j + 1) m` (odd quotient $2j+1$) as the sole halting mechanism reachable in principle. Quotienting $a = 2x$ collapses upstream's 8-branch `highLevelNext` into a 5-branch map `evenNext`.
2. **Exact 3-adic Halting Criterion & Sharp Logarithmic Shield**:
   `evalA a k m = none` iff $\exists q \in \mathbb{N},\ 2k + 1 = 3^a(6q + 1)$. Under the parity invariant $a_0 \equiv b_0 \pmod 2$, `drainB a₀ b₀ d₀ ≠ none` whenever $2b_0 \le 7 \cdot 3^{a_0}$ (sharp at $2b_0 - 1 = 7 \cdot 3^{a_0}$ for every $a_0 \ge 0$), confining 1-step halts to a narrow logarithmic corridor around $2x = d$.
3. **Skew-Linear Transducer Decomposition**:
   `drainB` is universally affine-covariant in $d$ (`drainB a b (d₁ + d₂)` shifts output $d'$ by $+d_2$), and whenever $a \equiv b \pmod 2$ and $2b \le 3^{a+1}$, zero underflows occur (`U = 0`) and `drainB (a + s) b d = some (.D (a' + s) d')` for all $s \in \mathbb{N}$ ($d'$ is completely independent of $a$). Thus outside the logarithmic strip, cascade steps evolve $d \mapsto d'$ as an autonomous 1-variable map preserving $d \bmod 2$, while turnarounds evolve $d'$ from $(x, d \bmod 2)$ alone and flip $d \bmod 2$.
4. **Strict Mass Growth, Finite Ancestor Forests, and Garden-of-Eden Halting States**:
   $M(x, d) = 4x + d$ increases by at least $+5$ on every step, ruling out cycles and bounding the entire backward ancestor forest in $\mathbb{N}^2$ of any state $s^*$ to depth $\le \lfloor M(s^*)/5 \rfloor$. Across all of $\mathbb{N}^2$, exactly 41 states ever halt at mass $\le 100$ (24 immediate 1-step halts and 17 strict ancestors of depth $\le 4$), while infinitely many 1-step halting states have empty preimage.
5. **18,000-Step Exact Compressed Trajectory ($M \approx 10^{1661}$) & Gauss Renormalization**:
   Using an $O(1)$-per-bit-run 3-adic evaluator (`experiments/gauss_diophantine_probe.py`), $18,000$ exact `evenNext` steps reach $5,521$-bit integers ($\approx 10^{1661}$, $> 10^{1589}\times$ beyond upstream's $1.5 \times 10^{72}$ horizon) with **zero underflows ($U = 0$)** across all $18,000$ steps ($\alpha_t \ge 75$ for $t \ge 10$). Normalized turnaround ratios match the Gauss continued-fraction density $\rho(u) = \frac{1}{(1+u)\ln 2}$ across all deciles within $\pm 0.0032$, yielding analytic bit growth $\approx 0.306425$ bits/step (empirical: `0.306722`).
6. **Cross-Cryptid Reductions & Refinements on Holdouts #568, #746, and #644**:
   - **#568**: Compact 22-state ($14 \times 8$) guarded two-DFA bisimulation in Lean 4 proving blank-tape equivalence with `#623` and lifting `IsClosedPatternSet`, `IsCryptid`, and `IsValidAcceleration` to `#568`.
   - **#746**: Proved the even-`b` parity shield and exact reload halting target $\{4 \cdot 2^n - n - 4 \mid n \in \mathbb{N}\} = \{0, 3, 10, 25, 56, \dots\}$, **correcting** the informal `- 6` constant in upstream `Hardness.lean` (line 407) to `- 4`.
   - **#644**: Proved the odd-`d` parity shield, proved that secondary `rem = 1` reloads `.E 0 (16 \cdot 2^k - 12)` ($k \ge 1$) never halt or re-reload, and discovered a `mod 4` congruence obstruction eliminating all odd cascade depths $k$, **strengthening** upstream `Hardness.lean`'s $2^{k+3}$ condition to the pure **base-4** portal target $b = 4 \cdot 4^{r+1} - r - 6 \in \{10, 57, 248, 1015, \dots\}$, $d = 2b + 1$.

---

## 3. What Has Been Formally Verified in Lean 4 (`formal/Holdout623/`)

All 8 library modules compile cleanly on `leanprover/lean4:v4.35.0-rc4` with zero `sorry`, zero `native_decide`, zero custom axioms, `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ on all 43 exported theorems, and standalone kernel replay via `leanchecker --fresh Holdout623`:

| Module | Key Verified Theorems |
|---|---|
| `formal/Holdout623/StateInvariant.lean` | `stateInv_reachable`, `reachable_H_odd`, `isHalt_target_iff_reaches_odd_A_rem`, `isDoesNotHalt_target_iff_forall_odd_A_rem` |
| `formal/Holdout623/Parity.lean` | `highLevel_reachable_a_even`, `is_valid_even_acceleration`, `isDoesNotHalt_iff_even_acceleration`, `evenNext_eq_exec` |
| `formal/Holdout623/Shield.lean` | `evalA_eq_none_iff` (constructive), `drainB_ne_none_of_shield`, `highLevelNext_eq_none_corridor` |
| `formal/Holdout623/Lyapunov.lean` | `highLevelNext_mass_strict_mono`, `highLevelNext_acyclic` |
| `formal/Holdout623/Sibling568.lean` | `isHalt_568_iff_623`, `isDoesNotHalt_568_iff_623`, `is_closed_pattern_set_568`, `isCryptid_568`, `is_valid_even_acceleration_568` |
| `formal/Holdout623/Cascade.lean` | `isCryptid_623`, `garden_of_eden_ten_halting_states`, `no_halt_below_googol` ($\ge 1,100$ steps, $4x+d \ge 10^{100}$), `evenNext_reachesIn_mass_bound`, `exact_backward_basin_le_100` |
| `formal/Holdout623/Transducer.lean` | `drainB_d_add`, `drainB_eq_none_iff_zero`, `drainB_shift_a`, `evenNext_cascade_even_shift`, `evenNext_turnaround_even_shift` |
| `formal/Holdout623/RelatedCryptids.lean` | `isCryptid_746`, `even_b_step_746`, `isDoesNotHalt_746_iff_avoids_expTarget`, `isCryptid_644`, `odd_d_step_644`, `reload_safe_644`, `isDoesNotHalt_644_iff_avoids_base4Target` |

To reproduce all checks from a clean build:
```bash
./scripts/verify_all.sh --clean
```

---

## 4. What Remains Conjectural (`[CONJECTURE]`)

- **`CONJ-007`**: `IsDoesNotHalt target` (and equivalently `IsDoesNotHalt target568`). Unresolved; supported computationally to $18,000$ accelerated steps ($4x + d \approx 10^{1661}$, heuristic remaining hazard $< 10^{-1650}$).
- **`CONJ-008`**: Exact zero-underflow (`U = 0`) along the entire forward orbit of `evenStart` for all $t \ge 1$ (observed on $18,000/18,000$ steps; by `drainB_shift_a`, `CONJ-008` implies `CONJ-007`).
- **`CONJ-010` & `CONJ-011`**: Equidistribution of normalized turnaround ratios under the Gauss measure $\frac{du}{(1+u)\ln 2}$ and logarithmic Diophantine separation $|2x_t - d_t| \ge \log_3(4x_t + d_t) + 6$ for large $t$.

---

## 5. Which Approaches Failed and Why (`journal/failed_approaches.md`)

- **`FAIL-001` (Modular congruences on $(a, d)$)**: Steps $5..5000$ visit $100\%$ of all even-$a$ residue pairs modulo every tested $M \in \{2, 3, \dots, 36\}$ because high-order ternary digits of $b_0$ feed into $L(b_0)$ and mix low-order residues.
- **`FAIL-002` (Uniformly bounded backward preimage depth on $\mathcal{H}_1$)**: Although halting states below mass $100$ die out at backward depth $\le 4$, deeper halting trajectories exist from $x_0 = 0$ (`.D 0 8` halts in 14 steps; `.D 0 345` in 30 steps).
- **`FAIL-003` (Linear cone separation $|2x - d| \ge \delta(4x + d)$)**: $|2x - d| / (4x + d)$ approaches $0$ (`1.394e-5` at step $6901$) as dictated by continuous Gauss density near $2x = d$.
- **`FAIL-004` (Synchronous base-2 / base-3 / base-6 finite automata)**: Over $18,000$ steps, $256/256$ 4-bit base-2 pairs, $729/729$ 3-trit base-3 pairs, and $1286/1296$ 2-digit base-6 pairs are visited due to carry-shearing between base-2 subtraction and base-3 digit summation.
- **`FAIL-005` (Algebraic curve invariants)**: Ruled out by unbounded mass growth combined with dense projective ratios in $(0, 1)$.

---

## 6. Strongest Remaining Research Direction (`journal/next_steps.md`)

Collapse each cascade run of $r_k$ autonomous `d ↦ τ(d)` steps (`evenNext_cascade_*_shift`) into a single **Gauss-era return map** on turnaround states, and analyze why $2x_k$ avoids the $O(\log d_{k, r})$ neighborhood of the partial sums $\sum_{j=0}^{r-1} 2\Delta(\tau^j(d_k))$ (`CONJ-008`). By `drainB_shift_a`, proving no-underflow ($2b_t \le 3^{\alpha_t + 1}$) along the orbit suffices immediately for `IsDoesNotHalt`.

---

## 7. Assessment of Potential Novelty (Subject to Literature Review)

- The `#568 ↔ #623` equivalence itself was previously established in Rocq in `busycoq` (`TM106`); our 22-state Lean 4 guarded two-DFA proof and `IsValidAcceleration` lift for `#568` provide its missing Lean/`cryptids` formalization rather than a new equivalence result.
- Subject to further community review (e.g., unpublished Discord notes), the following appear to be new contributions beyond upstream `cryptids` (`ab67d842db2f8a93efec9419fcdcb9ed19f495df`) and `busycoq`:
  1. Formal Lean 4 proofs of `#623`'s parity shields, 5-branch `EvenState` reduction, sharp $2b_0 \le 7 \cdot 3^{a_0}$ shield, skew-linear `drainB_shift_a` decomposition, exact global mass-$\le 100$ backward basin, and $10^{100}$ horizon certificate (plus $18,000$-step / $10^{1661}$ compressed simulation and Gauss-density characterization).
  2. Formal Lean 4 target reductions for **Holdout #746** (correcting upstream `Hardness.lean`'s `- 6` constant to `- 4` in $\{4 \cdot 2^n - n - 4\}$) and **Holdout #644** (proving secondary `rem = 1` reloads never halt and refining upstream's $2^{k+3}$ condition to the pure base-4 sequence $4 \cdot 4^{r+1} - r - 6$ via a `mod 4` obstruction).

See [`journal/README.md`](./journal/README.md) for the complete research notebook and [`journal/verification.md`](./journal/verification.md) for full axiom and kernel-checker logs.
