# Handoff & Autonomous Research Guide — BB(6) Holdout #623 & Sibling #568

## 1. Mission & Non-Negotiable Ground Rules
- **Goal**: Unconditionally resolve **BB(6) Holdout #623** (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`, seed ID `133227`) — and simultaneously **Sibling Holdout #568** (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`, seed ID `127966`) via `Holdout623.isHalt_568_iff_623` / `Holdout623.isDoesNotHalt_568_iff_623` — by proving and kernel-checking in Lean 4 (`v4.35.0-rc4`) either `IsDoesNotHalt target` or `IsHalt target` from `init []`.
- **Strict Verification Rules**:
  1. **Zero** `sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, or custom `axiom` declarations anywhere in `formal/` — **never write those words even inside Lean comments**, because `./scripts/verify_all.sh` scans `formal/` with `grep -rnE '\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^[[:space:]]*axiom\b'`.
  2. Keep `upstream/cryptids` 100% clean and unmodified at commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df`.
  3. Inside `formal/Holdout623/*.lean`, **never** `import Mathlib.*` directly; import only `Holdout623.*` or `BusyBeaver.*` (which transitively export Mathlib).
  4. Maintain strict epistemic rigor (`journal/failed_approaches.md` `FAIL-004`/`FAIL-005`): never conflate empirical histograms or heuristic Borel–Cantelli hazard sums with proved density or probability; never assume `NoUnderflowAt` is necessary for non-halting (`Underflow.lean` proves genuine harmless underflows survive and self-heal).

---

## 2. Current Verified State (Phase 8B & 8C Complete)
- **Lean 4 Formalization (`formal/Holdout623/` + `formal/Holdout623.lean`)**:
  - **20 Lean modules** (`19` library modules + root `formal/Holdout623.lean`), **189 `#print axioms`-audited theorems**, all using only `{propext, Classical.choice, Quot.sound}`, verified by `lake build` and `leanchecker`.
  - **12 independent Python verification suites** in `experiments/` (`exit code 0`).
- **Fast Workflow Tip (Important on `/mnt/harddrive` HDD!)**:
  - Calling `nix develop` repeatedly or running `leanchecker` 20 times sequentially reads Mathlib `.olean`s from `/mnt/harddrive` repeatedly (~10 min).
  - For fast ~12-second single-file Lean typechecking during proof development, invoke `lean` directly with `LEAN_PATH` (first cold-cache run takes ~60s; subsequent runs with warm page cache take ~12–20s):
    ```bash
    LEAN_PATH="/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/subverso/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/MD4Lean/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/illuminate/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/Cli/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/batteries/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/Qq/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/aesop/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/proofwidgets/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/importGraph/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/plausible/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/verso/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/mathlib/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/packages/mathlib/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/upstream/cryptids/.lake/build/lib/lean:/mnt/harddrive/Projects/Scraps/Busy_Beaver/formal/.lake/build/lib/lean" \
      /home/milan/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin/lean \
      /mnt/harddrive/Projects/Scraps/Busy_Beaver/formal/Holdout623/<Module>.lean
    ```
  - **Lean Tactic Pitfalls**:
    1. Never run `omega`, `push_cast`, or multi-variable `nlinarith` when `theta`, `deltaA`, `roundsL`, `minA`, or `psi` (`WellFounded.fix` definitions) appear in hypotheses; generalize them first (`set th_n := theta β; clear_value th_n`), use `linarith only [...]` / `Nat.mul_le_mul`, or extract pure-arithmetic `private theorem` helpers (`BottcherAndTelescoping.lean`, `DigitCountAndAffRLE.lean`).
    2. Never run `dsimp [k]` on an expression containing `3 ^ k` when `k` is `set`-bound to a linear combination with constant `+ 30` (causes `whnf` explosion); always save `hk_def : k = ... := rfl` and `clear_value k`.

---

## 3. Exact Mathematical Architecture Reached So Far

### Complete Reduction Chain (`State` → `HighLevelState` → `EvenState` → `eraNext`)
1. **Parity Shield (`StateInvariant.lean`, `Parity.lean`)**:
   Every reachable `HighLevelState.D a d` from `.D 0 7` has even `a = 2 * x`, eliminating Halt Type I and reducing `#623` (and `#568` via `Sibling568.lean`) to the 5-branch map `evenNext` on `EvenState.D x d` from `evenStart = .D 0 7`:
   - `IsDoesNotHalt target ↔ ¬ CollatzHalts evenNext evenStart`.
2. **Fuel-Free Turnaround-to-Turnaround Era Acceleration (`Era.lean`, `EraFiber.lean`, `EraReturnMap.lean`)**:
   Collapsing each maximal cascade run plus one turnaround gives `eraNext` on non-cascade states (`2 * x < casOffset d`):
   - `IsDoesNotHalt target ↔ ¬ CollatzHalts eraNext evenStart`.
   - Every zero-underflow era from `.D x₀ d₀` (`p = d₀ % 2`, `u = x₀ - p`, `B_r = eraFiberBase x₀ p r` satisfying `B_r + minA(β_r) ≤ d₀ < B_{r+1}`) evaluates in **exact closed form** (`eraNext_closed_form_zero`, `eraNext_closed_form_succ`):
     $$2 x_1 = B_{r+1}(x_0, p) - d_0 - 2(1 - p), \qquad d_1 = \tau_{\mathrm{cas}}^{[r+1]}\!\bigl(\mathrm{turnInitD}(x_0, p)\bigr), \qquad d_1 \bmod 2 = 1 - p.$$
   - Conversely, `eraNext (.D x₀ d₀) = none` iff $\exists k \ge 0,\ d_0 - B_k(x_0, p) \in \mathcal{H}(\beta_k(x_0, p))$ (`eraNext_eq_none_iff_fiber`), and zero harmless underflows can ever occur inside a halting era (`eraNext_eq_none_imp_noUnderflowAt`).
3. **Exact `{-1, +1, +3}` Digit-Count Decomposition, Diagonalized Coordinates, Exact Telescoping & Böttcher Conjugacy (`DiagonalizedEra.lean`, `BottcherAndTelescoping.lean`, `DigitCountAndAffRLE.lean`)**:
   - Exact `{-1, +1, +3}` digit counts (`DigitCountAndAffRLE.lean`):
     $$\theta(b) = 4\,n_{+1}(b) + 2\,n_{-1}(b), \qquad \mathrm{deltaA}(b) = n_{+3}(b) - n_{+1}(b) - n_{-1}(b), \qquad \mathrm{roundsL}(b) = n_{+1}(b) + n_{+3}(b),$$
     with sharp universal bounds `2 * minA b ≤ theta b` (`two_minA_le_theta`), `3^(L-1) < 2*b ∧ 2*b + 3 ≤ 3^(L+1)` (`digitLen13_pow3_sandwich`), and parity-free `2 * b ≤ 3 ^ m → digitLen13 b ≤ m ∧ minA b ≤ m` (`minA_le_of_pow3`).
   - Setting $\tilde{d} = d + 4 + 3(d \bmod 2) = \mathrm{casOffset}(d) + 2$ and $\Delta(x, d) = \mathrm{casOffset}(d) - 2x$:
     $$\widetilde{\tau_{\mathrm{cas}}(d)} = 3\tilde{d} + \theta(\mathrm{casBeta}(d)), \qquad \widetilde{\mathrm{turnInitD}(u+p, p)} = 6u + 10 + \theta(2u+1).$$
   - **Exact Era Fiber Telescoping (`two_eraFiberBase_telescoped`)**:
     $$2\,B_k(u + p, p) + 2u + 12 + 2p + 4(k + 1) + 2\,\mathrm{eraRoundsSum}(u, p, k) = 3\,\widetilde{\tau_{\mathrm{cas}}^{[k]}\!\bigl(\mathrm{turnInitD}(u + p, p)\bigr)}.$$
   - **Exact Zero-Underflow Era Mass Law (`eraNext_zero_underflow_*_mass_eq`)**:
     $$M(s_1) = 4x_1 + d_1 = 2u + 2d_0 + 8 - 2p + 4(r + 1) + 2\,\mathrm{eraRoundsSum}(u, p, r).$$
   - **Harmless-Underflow Self-Healing (`Underflow.lean`, `RecoveryAndBackward.lean`, `DiagonalizedEra.lean`)**:
     Any surviving underflow resets into $3^{2x_1 + 2} + 3 \le 2d_1$, flips parity by `drainBResets` (`drainB_parity_reset_law`), guarantees $\Theta(x_1)$ safe zero-underflow steps (`post_underflow_multi_step_safe_tower`), and supplies `isDoesNotHalt_of_invariant_allowing_underflow`.

### Proved Impossibility Theorems (Why Standard BB(6) Certificate Engines Fail on `#623` / `#568`)
1. **No Pure Modular / Profinite Invariant (`Valuation.lean`, `GrowthAndAutomata.lean`)**:
   `evenNext_surjective_mod2D` and `halt1_dense_mod2D` prove 1-step halting states and transitions are dense in $(\mathbb{Z}/M\mathbb{Z})^2$ for every $M \ge 1$.
2. **No Two-DFA Regular CTL Certificate (`GrowthAndAutomata.lean`)**:
   `ctlCheck_target_eq_false` and `ctlCheck_target568_eq_false` prove no regular Two-DFA closed tape invariant of any finite size $(n_L, n_R)$ exists.
3. **No Finite Union of 1-Parameter `AffRLE` Affine Rays or Rational Slope Eigenvector (`BottcherAndTelescoping.lean`, `DigitCountAndAffRLE.lean`)**:
   `slopeSemigroup_no_parallel_vector` lifts `slopeSemigroup_no_integer_eigenvalue` via Gauss's Rational Root Lemma to rule out all rational eigenvalues in the positive cone, and **`no_finite_union_affine_rays_closed_evenNext`** unconditionally rules out every nonempty finite union of 1-parameter affine rays (plus arbitrary finite exception sets) under `evenNext`.
4. **No Diagonal-Straddling 2D Affine Lattice Cone (`DigitCountAndAffRLE.lean`)**:
   **`affineCone_straddling_contains_unbounded_halt1`** proves every 2D affine lattice cone $(m, n) \mapsto .D(a_1 m + a_2 n + x_0, c_1 m + c_2 n + d_0)$ with $c_1 < 2a_1$ and $2a_2 < c_2$ contains unboundedly many 1-step halting states.
5. **No Local Multi-Era Macro-Scale Diophantine Obstruction (`FAIL-013`, `experiments/phase8c_multi_era_and_diophantine_probe.py`)**:
   At $M \approx 10^{100}$ (`333`-bit integers), `600/600` tested macro-scale seeds produce valid 2-era halting chains, and explicit **7-era pure zero-underflow halting chains** exist at 333-bit scale (`6` consecutive `r = 0` eras with `~332`-bit margins crashing into `HALT at r = 1, alpha = 64 < minA = 80`). *(Note: for `(0, 7)`, Era 20 has `d_bits = 15`, Era 399 has `d_bits = 207`, and mass $\ge 10^{100}$ is reached around `1,100` `evenNext` steps, `no_halt_below_googol`.)*

---

## 4. Concrete Next Research Directions Toward Final Resolution (`IsDoesNotHalt` vs `IsHalt`)

Now that regular Two-DFA CTL, pure modular/profinite invariants, arbitrary finite unions of 1-parameter `AffRLE` rays, diagonal-straddling 2D affine lattice cones, and local macro-scale multi-era backward obstructions are all rigorously eliminated (`FAIL-001`–`FAIL-013`), any remaining path must operate outside all of those classes:
1. **Non-Straddling / Finite-Union 2D Cone & Piece-Wise Polyhedral / Semilinear Obstructions (Phase 9A)**:
   - Extend `affineCone_straddling_contains_unbounded_halt1` + `no_finite_union_affine_rays_closed_evenNext` to test whether **any** finite union of 2D Presburger / semilinear sets (even non-straddling cones strictly inside $d < 2x$ or $d > 2x$) can be forward-closed under `evenNext` (using the fact that cascade maps shrink $2x/d$ across the diagonal into turnaround and turnaround reflects back).
2. **Global Orbit-Specific / Non-Semilinear Invariants or Diophantine Approximation Along `(0, 7)` (Phase 9B)**:
   - Because macro-scale generic halting chains of length $\ge 7$ exist (`FAIL-013`), proving non-halting for `(0, 7)` requires either:
     - a **non-semilinear / transcendental-like global invariant** (e.g., an arithmetic/Böttcher conjugacy invariant linking $\Phi(d_t)$ and $2x_t$ that is preserved along `(0, 7)` yet avoids the discrete halting fibers $B_k(x, p) + \mathcal{H}(\beta_k)$), or
     - a direct **Collatz-type breakthrough** on 3-adic / base-3 piecewise-affine dynamics (`IsDoesNotHalt target ↔ ¬ CollatzHalts eraNext evenStart`), noting candidly that Holdout #623 now sits squarely at the genuine Collatz-hardness frontier of BB(6).
