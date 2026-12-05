# Session 01 Log — Initial Setup, Literature Audit, Exact Invariants & Counterexamples

- **Environment**: Created reproducible `flake.nix` + `flake.lock`; cloned `google-deepmind/cryptids` (`ab67d842db2f8a93efec9419fcdcb9ed19f495df`); verified Lean `v4.35.0-rc4` build of upstream `#623` and standalone `formal/Holdout623` package.
- **Literature Audit**: Confirmed `#623` (`133227`) and its regular-language equivalent `#568` (`127966`, `busycoq` `TM106`) are open holdouts across `cryptids`, `busycoq` (`BB6` + 127 PRs), and `arXiv:2610.22603`. Discovered that upstream `Hardness.lean` only noted the odd-$a_H$ parity shield heuristically (`756/756` simulated entries) without a formal Lean proof.
- **Simulator & Horizon**: Built `experiments/sim_623.py` with $O(1)$-per-run 3-adic `evalA_fast`, cross-checked against `evalA` (9,000 cases) and raw TM execution (500,000 steps), and pushed exact accelerated simulation to 20,000 high-level steps ($a + d \approx 2^{6137} \approx 10^{1847}$, far beyond upstream's $1.5 \times 10^{72}$ horizon).
- **Theorems Proved Mathematically (Queued for Lean 4 Verification)**:
  1. `THM-PARITY-A`: Universal parity invariant (`a % 2 = 0` on all reachable `.D a d`), unconditionally eliminating Halt Type I and yielding a single-exit-gate `EvenState` acceleration.
  2. `THM-EVALA-HALT-IFF` & `COR-SIZE-BOUND`: Exact 3-adic halting criterion $2k + 1 = 3^a(6q + 1)$ with $q \ge 1$ odd under parity invariant.
  3. `THM-DRAINB-SHIELD` & `THM-HALT1-CORRIDOR`: Universal telescoping inequality $2b_0 - 1 \ge 7 \cdot 3^{a_0}$ required for `drainB(a0,b0,d0)` to halt (sharp for every $a_0 \ge 0$), confining all 1-step even-$a$ halts to a logarithmic strip around $a = d$.
  4. `THM-MASS-CONSERVATION` & `THM-STRICT-LYAPUNOV`: Exact conservation law $\Delta(2a + 3b + d) = 2 - \varepsilon \in \{1, 2\}$ per `drainB` step, proving $2a' + d' \ge 2a + d + 5$ across every `highLevelNext` step (universal acyclicity and finite predecessors).
- **Hypotheses Falsified**:
  - `FAIL-001`: Complete equidistribution of `(a mod M, d mod M)` across all even-$a$ pairs for all tested $M \le 36$.
  - `FAIL-002`: Non-emptiness of multi-step halting trees even from `a = 0` (`.D 0 8` halts in 14 steps, `.D 0 73` in 6 steps, `.D 0 345` in 30 steps).
  - `FAIL-003`: Ratio $|a - d| / (a + d)$ approaches $0$ arbitrarily closely ($2.09 \times 10^{-5}$ at step 6900).
