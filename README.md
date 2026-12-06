# Mathematical Investigation of BB(6) Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`)

> **Research Status Summary**: **Holdout #623 remains OPEN** (`IsDoesNotHalt` / `IsHalt` from the blank tape is not yet unconditionally resolved). This repository contains a reproducible Nix + Lean 4 (`v4.35.0-rc4`) formalization (`formal/Holdout623/`, **17 library modules + root `Holdout623.lean` = 18 modules, 159 `#print axioms`-audited theorems**, zero `sorry`, zero `native_decide`, replay-checked with `leanchecker`) and computational testbed (`experiments/`) establishing:
> 1. Complete elimination of Halt Type I, 5-branch `EvenState` reduction, division-free **pure base-3 sector coordinates** (`highLevelNext_even_pure_base3`), fuel-free turnaround-to-turnaround **Era-Return acceleration** (`eraNext`), **global `tauCas` and `turnInitD` injectivity** (`tauCas_injective`, `turnInitD_injective`), **exact pairwise-disjoint parametric era halting fibers** (`eraNext_eq_none_iff_fiber`, `isDoesNotHalt_target_iff_avoids_era_fibers`), **unified closed-form Era-Return Map & 1D-driven backward reconstruction** (`eraNext_closed_form_zero`, `eraNext_closed_form_succ`, `eraNext_unique_preimage_of_r`), and **sharp universal 2-era exponential growth** ($3M_0 + 15 \le 2M_2$, even under harmless underflows);
> 2. Global single-layer `{-1, +1, +3}`-ternary elimination of `evalA` (`drainBSingle`), sharp double-extremal digit-sum bounds (`3b ≤ psi b ≤ 3b + 4m`), **diagonalized `(dTilde, turnGap)` coordinates & parity-free Euclidean `(u, v)` boundaries** (`dTilde_tauCas`, `dTilde_turnInitD`, `isCascadeState_iff_euclidean`), and an index-8 2-adic sublattice law;
> 3. **Exact $v_3(b+1)$ harmless-underflow trichotomy**, **exact reset parity-flip law** (`drainB_parity_reset_law`), **exponential post-underflow self-healing** into $3^{2x_1 + 2} + 3 \le 2d_1$ with **arbitrary-horizon $(k+1)$-step safe cascade towers** (`post_underflow_multi_step_safe_tower`), **two-sided Diophantine threshold separation** (`isDoesNotHalt_of_two_sided_fiber_separation`), zero harmless underflows inside any halting era, and an **infinite sequence of global Garden-of-Eden halting states**;
> 4. Exact resolution of both the **single-step ternary-Möbius Gauss dynamics** ($\frac{1}{1+w}$, `ternaryMobius_perron_frobenius_gauss`) and the **Poincaré Era-Return base-3 piecewise-Möbius continued-fraction dynamics** with exact Perron–Frobenius eigenfunction $\frac{1}{(1+\rho)(1+2\rho)}$ (`base3Gauss_perron_frobenius_sum`);
> 5. **Universal 2D modular surjectivity & halting density** (`evenNext_surjective_mod2D`, `halt1_dense_mod2D`), **unconditional impossibility of Two-DFA regular CTL certificates** (`ctlCheck_target_eq_false`, `ctlCheck_target568_eq_false`) of any finite state count $(n_L, n_R) \in \mathbb{N}^2$ for `#623` and `#568`, empirical $9^p$ Myhill–Nerode blowup of coupled synchronous base-3 regular languages (`FAIL-009`), and complete congruence/Mahler/blank-left-tape (`k = 172` Era-18) separation benchmarks (`FAIL-010`–`FAIL-012`);
> 6. Full blank-tape equivalence and acceleration for sibling **Holdout #568**, certified non-halting below mass $10^{100}$ in Lean (and 1,000 closed-form eras $\sim 10^{158}$ in `experiments/`), and exact exponential/base-4 halting-target theorems for sibling cascade **Holdouts #746 and #644**.

---

## 1. What Was Already Known (`[UPSTREAM-VERIFIED]`)

- **Upstream `google-deepmind/cryptids`** (pinned unmodified at commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df` in `upstream/cryptids/`):
  - `BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean` proves `IsClosedPatternSet` on $D_{\mathrm{cfg}}(a,b,c,d)$ ($c \le 1$) and `IsValidAcceleration` for both `next` and the 2-counter Poincaré section `HighLevelState.D a d` (`highLevelStart = .D 0 7`, transition `highLevelNext`).
  - `BusyBeaver/BB6/HardnessEvidence.lean` proves 1-step halting witnesses on odd $a < d + 3$.
  - `BusyBeaver/BB6/Hardness.lean` notes *heuristically* from simulation ($1.5 \times 10^{72}$ visits, $756/756$ turnarounds) that entries into $H_{\mathrm{mid}}$ have odd $a_H$, and notes that sibling **Holdout #568** (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`) was *"excluded while proof work continues"*. Upstream did **not** formally prove the parity shield in Lean, formalize `#568`, eliminate `evalA`, analyze harmless underflows or era-return acceleration, or prove the exponential halting target sets stated heuristically for `#746` and `#644`.
- **Community `ccz181078/busycoq`** (`verify/Eqv_RegularPairs.v`, `Module TM106`):
  - Proved in Rocq via a 74-state regular-language DFA that `#623` and `#568` are halting-equivalent on the blank tape.

---

## 2. Key Mathematical Results Established in This Repository

1. **Universal Parity Shields, 5-Branch `EvenState` Reduction & Single-Layer Transducer (`StateInvariant.lean`, `Parity.lean`, `SingleLayer.lean`)**:
   Every reachable `HighLevelState.D a d` from `.D 0 7` has even $a = 2x$, eliminating Halt Type I and collapsing `highLevelNext` to a 5-branch map `evenNext` on `EvenState`. Globally across all $(a, b, d) \in \mathbb{N}^3$ (including halting and underflow regimes), `drainB` collapses without `evalA` to a single-layer `{-1, +1, +3}`-ternary recurrence `drainBSingle` (`drainBSingle_eq_drainB`), with exact non-underflowing threshold $a \ge \mathrm{minA}(b)$ (`drainB_eq_of_ge_minA`), sharp digit-sum bounds $3b \le \psi(b) \le 3b + 4m$ for $2b \le 3^m$ (`psi_sharp_sandwich`, both bounds sharp), parity-sector injectivity (`psi_injective_of_parity`), and an index-8 2-adic sublattice congruence $(\theta(b) + 2b + 2\,\mathrm{roundsL}(b)) \bmod 4 = 0$ (`theta_mod_four_law`).
2. **Harmless-Underflow Trichotomy, Post-Underflow Self-Healing & Infinite Garden-of-Eden Sequence (`Shield.lean`, `Underflow.lean`, `GrowthAndAutomata.lean`)**:
   While $2b_0 \le 7 \cdot 3^{a_0}$ suffices to prevent halting (`drainB_ne_none_of_shield`), zero-underflow is **not necessary** for non-halting: `drainB_zero_pow3_trichotomy` classifies $a = 0$ behavior by $b + 1 = 3^m u$ ($3 \nmid u$), and `harmlessB a m` survives genuine underflows arbitrarily far beyond $7 \cdot 3^a$ (`drainB_harmlessB`). Every surviving underflow resets the trajectory into the deep turnaround cone $6x_1 + 6 \le d_1$ (`drainBEven_post_underflow_safe`), ruling out consecutive underflows (`evenNext_no_consecutive_underflows`), proving **zero harmless underflows can occur inside any halting era** (`eraNext_eq_none_imp_noUnderflowAt`), and yielding `isDoesNotHalt_of_invariant_allowing_underflow`. Comparing 19 mod-54 halting families against $\psi(b) \ge 3b$ yields a strictly increasing infinite sequence of global **Garden-of-Eden 1-step halting states** (`infinite_garden_of_eden_halting_sequence`), while `.D 0 0` is Garden-of-Eden and the unique predecessor of `evenStart = .D 0 7` (`evenStart_unique_predecessor`).
3. **Closed-Form Era-Return Map, Diagonalized `(dTilde, turnGap)` Coordinates & Base-3 Poincaré–Gauss Dynamics (`Era.lean`, `EraFiber.lean`, `EraReturnMap.lean`, `DiagonalizedEra.lean`)**:
   Collapsing each maximal cascade run plus one turnaround yields a certified fuel-free **Era-Return map** `eraNext` (`is_valid_era_acceleration`) satisfying the sharp universal 2-era exponential growth bound $3M_0 + 15 \le 2M_2$ (`eraNext_two_step_exponential_growth`). Globally across all $d \in \mathbb{N}$, `tauCas` and `turnInitD` are both injective (`tauCas_injective`, `turnInitD_injective`), `eraFiberBase` partitions $\mathbb{N}$ uniquely (`eraFiberBase_partition`), and every zero-underflow era across any cascade depth $r \ge 0$ evaluates in exact closed form (`eraNext_closed_form_zero`, `eraNext_closed_form_succ`, `eraNext_unique_preimage_of_r`). Setting `dTilde d := d + 4 + 3 * (d % 2)` and `turnGap x d := casOffset d - 2 * x` diagonalizes `tauCas` (`dTilde_tauCas`), makes Turnaround initialization parity-free (`dTilde_turnInitD`), unifies the Cascade/Turnaround boundary into $v \le u$ (`isCascadeState_iff_euclidean`), proves exact reset parity counting across arbitrary harmless underflows (`drainB_parity_reset_law`), reduces zero-underflow survival to a single **two-sided threshold distance** (`isDoesNotHalt_of_two_sided_fiber_separation`), and proves that the Poincaré Era-Return projective skeleton $G_3(\rho) = 3^{-(r+1)}(\rho^{-1} - \frac{3^{r+1}-1}{2})$ has exact Perron–Frobenius eigenfunction $\frac{1}{(1+\rho)(1+2\rho)}$ (`base3Gauss_perron_frobenius_sum`).
4. **Archimedean Backward Sparsity vs Non-Archimedean Surjectivity & Two-DFA CTL Impossibility (`Cascade.lean`, `Valuation.lean`, `GrowthAndAutomata.lean`)**:
   Every state `.D x' d'` with $d' < 6x' + 6$ ($d' \ne 14$) has global in-degree $\le 2$ (`evenNext_unique_predecessor_per_cone_of_lt`), and `evenStart` is kernel-verified past $1,100$ steps and mass $10^{100}$ (`no_halt_below_googol`). Conversely, zero-underflow transitions and 1-step halting states both populate **every** 2D residue class modulo $M$ arbitrarily far out (`evenNext_surjective_mod2D`, `halt1_dense_mod2D`), proving **unconditionally** that no pure modular/profinite invariant (`FAIL-006`) and **no Two-DFA regular closed tape language certificate (`BusyBeaver.CtlCert.ctlCheck`) of any finite state count $(n_L, n_R)$** exists for `#623` or `#568` (`ctlCheck_target_eq_false`, `ctlCheck_target568_eq_false`, `FAIL-008`).
5. **Cross-Cryptid Reductions on Holdouts #568, #746, and #644 (`Sibling568.lean`, `RelatedCryptids.lean`)**:
   - **#568**: 22-state ($14 \times 8$) guarded two-DFA bisimulation in Lean 4 proving blank-tape equivalence with `#623` and lifting `IsClosedPatternSet`, `IsCryptid`, and `IsValidAcceleration`.
   - **#746**: Proved the even-`b` shield and exact halting target $\{4 \cdot 2^n - n - 4 \mid n \in \mathbb{N}\}$, **correcting** upstream `Hardness.lean`'s `- 6` constant to `- 4`.
   - **#644**: Proved secondary `rem = 1` reloads never halt (`reload_safe_644`) and refined upstream's $2^{k+3}$ condition via a `mod 4` obstruction to the pure **base-4** portal sequence $b = 4 \cdot 4^{r+1} - r - 6$, $d = 2b + 1$.

---

## 3. Lean 4 Formalization Overview (`formal/Holdout623/`)

All 17 library modules + root `Holdout623.lean` compile cleanly on `leanprover/lean4:v4.35.0-rc4` with zero `sorry`, zero `native_decide`, zero custom axioms, `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ on all **159 audited theorems**, and standalone kernel replay via `leanchecker`:

| Module | Key Verified Theorems |
|---|---|
| `formal/Holdout623/StateInvariant.lean` | `stateInv_reachable`, `reachable_H_odd`, `isHalt_target_iff_reaches_odd_A_rem`, `isDoesNotHalt_target_iff_forall_odd_A_rem` |
| `formal/Holdout623/Parity.lean` | `highLevel_reachable_a_even`, `is_valid_even_acceleration`, `isDoesNotHalt_iff_even_acceleration`, `evenNext_eq_exec` |
| `formal/Holdout623/Shield.lean` | `evalA_eq_none_iff` (constructive), `drainB_ne_none_of_shield`, `highLevelNext_eq_none_corridor` |
| `formal/Holdout623/Lyapunov.lean` | `highLevelNext_mass_strict_mono`, `highLevelNext_acyclic` |
| `formal/Holdout623/Sibling568.lean` | `isHalt_568_iff_623`, `isDoesNotHalt_568_iff_623`, `is_closed_pattern_set_568`, `isCryptid_568`, `is_valid_even_acceleration_568` |
| `formal/Holdout623/Cascade.lean` | `isCryptid_623`, `garden_of_eden_ten_halting_states`, `no_halt_below_googol` ($\ge 10^{100}$), `evenNext_reachesIn_mass_bound`, `exact_backward_basin_le_100` |
| `formal/Holdout623/Transducer.lean` | `drainB_d_add`, `drainB_eq_none_iff_zero`, `drainB_shift_a`, `evenNext_cascade_*_shift`, `evenNext_turnaround_*_shift` |
| `formal/Holdout623/RelatedCryptids.lean` | `isCryptid_746`, `isDoesNotHalt_746_iff_avoids_expTarget`, `isCryptid_644`, `reload_safe_644`, `isDoesNotHalt_644_iff_avoids_base4Target` |
| `formal/Holdout623/SingleLayer.lean` | `drainBSingle_eq_drainB`, `drainB_d_ge_three_mul`, `drainB_eq_of_ge_minA`, `psi_sharp_sandwich`, `psi_extremal_low`, `psi_extremal_high`, `psi_injective_of_parity` |
| `formal/Holdout623/Underflow.lean` | `drainB_harmlessB`, `drainB_zero_six_mul_recovery` (constructive), `drainBEven_post_underflow_safe`, `evenNext_no_consecutive_underflows`, `isDoesNotHalt_of_invariant_allowing_underflow`, `infinite_garden_of_eden_halting_sequence` |
| `formal/Holdout623/Era.lean` | `evenNext_*_mass_law`, `evenNext_*_projective_bound`, `is_valid_era_acceleration`, `eraNext_turnaround_parity_flip`, `ternaryMobius_perron_frobenius_gauss`, `eraCylinder_gaussRatio_excess`, `eraCylinder_telescoping_limit_gap` |
| `formal/Holdout623/Valuation.lean` | `theta_mod_four_law`, `predecessor_no_underflow_of_lt_cone`, `evenNext_unique_predecessor_per_cone_of_lt`, `psi_surjective_mod`, `evenNext_surjective_mod2D` |
| `formal/Holdout623/GrowthAndAutomata.lean` | `drainB_zero_pow3_trichotomy`, `eraNext_eq_none_imp_noUnderflowAt`, `evenStart_unique_predecessor`, `eraNext_two_step_exponential_growth`, `halt1_dense_mod2D`, `ctlCheck_target_eq_false`, `ctlCheck_target568_eq_false` |
| `formal/Holdout623/RecoveryAndBackward.lean` | `highLevelNext_even_pure_base3`, `evenNext_cascade_mass_eq`, `evenNext_underflow_exp_bound`, `evenNext_unique_predecessor_per_cone_of_lt_pow3`, `cascade_safe_tower`, `post_underflow_multi_step_safe_tower` |
| `formal/Holdout623/EraFiber.lean` | `tauCas_injective`, `casBase2X_strict_gap`, `cascadeRun_eq_none_iff_fiber`, `eraFiberBase_disjoint_lt`, `eraNext_eq_none_iff_fiber`, `eraNext_d_eq_tauCasIter_of_lt_pow3`, `isDoesNotHalt_target_iff_avoids_era_fibers` |
| `formal/Holdout623/EraReturnMap.lean` | `turnInitD_injective`, `eraFiberBase_succ_sub`, `eraFiberBase_partition`, `eraNext_closed_form_zero`, `eraNext_closed_form_succ`, `eraNext_backward_reconstruction`, `eraNext_unique_preimage_of_r` |
| `formal/Holdout623/DiagonalizedEra.lean` | `dTilde_tauCas`, `dTilde_turnInitD`, `isCascadeState_iff_euclidean`, `drainB_parity_reset_law`, `isDoesNotHalt_of_two_sided_fiber_separation`, `base3Gauss_perron_frobenius_sum` |

To reproduce all checks from a clean build:
```bash
./scripts/verify_all.sh --clean
./scripts/verify_all.sh --fresh-checker
```

---

## 4. Conjectural Boundary & Proved Obstructions

- **Open Conjectures (`journal/conjectures.md`)**:
  - `CONJ-007`: `IsDoesNotHalt target` (and `IsDoesNotHalt target568`). Supported computationally through $18,000$ exact `evenNext` steps ($4x + d \approx 10^{1661}$; heuristic Borel–Cantelli tail estimates are treated strictly as non-rigorous motivation, not established probabilities).
  - `CONJ-008`: Zero-underflow (`NoUnderflowAt s_t`) along the forward orbit of `evenStart` for all $t \ge 1$ (sufficient for `CONJ-007`, **not necessary** by `Underflow.lean`).
  - `CONJ-010`, `CONJ-011` & `CONJ-014`: Discrete orbit equidistribution of $w_t = d_t / (4x_t + d_t)$ under the proved ternary-Möbius invariant Gauss measure $\frac{dw}{(1+w)\ln 2}$, reciprocal-linear close-approach separation $|2x_t - d_t| \gtrsim M_t / O(t)$, and backward `eraNext` basin contraction ($\approx (1/2)^k$ per era depth $k$).
- **Falsified Approaches & Proved Obstructions (`journal/failed_approaches.md`)**:
  - `FAIL-001` & `FAIL-006`: Pure modular / profinite congruence invariants on `EvenState` — **unconditionally ruled out** by `evenNext_surjective_mod2D` (`Valuation.lean`).
  - `FAIL-002`: Uniformly bounded backward extinction depth on $\mathcal{H}_1$ (`.D 0 345` halts in 30 steps; `.D 82 325` halts in 38 steps).
  - `FAIL-003`: Linear cone gap $|2x - d| \ge \delta(4x + d)$ (reaches $1.394 \times 10^{-5}$ at step $6901$).
  - `FAIL-004`, `FAIL-008` & `FAIL-009`: Fixed-window LSB/MSB digit invariants, digit-sum congruences, **arbitrary-size Two-DFA regular closed tape language certificates (`ctlCheck`)** (unconditionally proved impossible in `GrowthAndAutomata.lean`), and coupled synchronous base-3 regular languages ($9^p$ Myhill–Nerode blowup on $\mathrm{EvenState} \setminus \mathcal{B}_\infty$ and orbit trit pumping).
  - `FAIL-005`: Bounded-sublevel polynomial invariants *(proved via `evenNext_mass_strict_mono`; general unbounded algebraic curves remain open since finite-orbit agreement with Gauss density does not prove topological or Zariski density)*.
  - `FAIL-007`: Direct identification of `eraNext` with Euclidean Gauss continued fractions *(proved in `Era.lean` to be a 2-branch ternary-Möbius map with $\Theta(3^{-r})$ cylinder decay)*.

See [`journal/README.md`](./journal/README.md) for the complete research notebook and [`journal/verification.md`](./journal/verification.md) for full axiom and kernel-checker logs.
