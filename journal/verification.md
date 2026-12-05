# Verification Log & Audit Protocol

## 1. Environment & Upstream Baseline Verification
- **OS / Hardware**: NixOS Linux, 20-thread Intel i9-10850K, 62 GiB RAM.
- **Nix Environment**: `/mnt/harddrive/Projects/Scraps/Busy_Beaver/flake.nix` (`flake.lock` pinned).
- **Lean Toolchain**: `leanprover/lean4:v4.35.0-rc4` (`commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364`, exact match with `upstream/cryptids/lean-toolchain`).
- **Upstream Commit**: `https://github.com/google-deepmind/cryptids` at `ab67d842db2f8a93efec9419fcdcb9ed19f495df` (`git -C upstream/cryptids status --porcelain` empty, 100% unmodified).
- **Automated Verification Suite**:
  - Command: `./scripts/verify_all.sh --clean` (and `./scripts/verify_all.sh --clean --fresh-checker` for full transitive Mathlib + Cryptids + Holdout623 `.olean` replay).
  - Exit status: `0` (`3282/3282` jobs built from clean `formal/.lake/build`, 0 errors, 0 warnings, 0 forbidden tokens `sorry`/`admit`/`sorryAx`/`axiom`/`native_decide`/`unsafe`, 43 `#print axioms` checks passing, `leanchecker` replay passing on all 9 modules, `leanchecker --fresh Holdout623` passing with exit code `0`).

---

## 2. Independent Simulator Cross-Checks (`experiments/`)
1. **`experiments/sim_623.py`**:
   - Cross-checked recursive `evalA_spec` vs closed-form 3-adic `evalA_fast` across $9,000$ inputs $(a, k, m) \in [0,14] \times [0,599] \times \{7\}$: **100% exact match**.
   - Cross-checked raw Turing machine simulator on `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` over $400,000+$ raw steps from blank tape against `highLevelNext`:
     - Raw step `66` reaches `D(0, 7)` (`highLevelStart`).
     - Raw step `353` visits intermediate `D(10, 0)` inside `B1` en route to `D(6, 14)` at raw step `639`, followed by `D(6, 31)` at step `1954`, `D(26, 26)` at step `5841`, `D(2, 83)` at step `12472`, `D(84, 10)` at step `32989`, `D(74, 38)` at step `36707`, `D(30, 138)` at step `52895`, `D(108, 101)` at step `111720`, and `D(2, 321)` at step `203970` — matching `highLevelNext` 100% identically.
2. **`experiments/transducer_decomposition_probe.py`**:
   - Cross-checked exact conservation `2a' + d' = 2α + 3β + δ + 2L - U` across $10,000$ `(a, b, d)` triples, halting fiber cardinalities `|H(β)| ∈ {0..5}` across $\beta < 30,000$, and verified $U = 0$ on steps $1..8000$.
3. **`experiments/gauss_diophantine_probe.py`**:
   - Cross-checked $O(1)$-per-bit-run `evalA_fast` against `evalA_slow` across $10,000$ inputs (100% exact match) and executed $18,000$ exact `evenNext` steps (`5,521` bits $\approx 10^{1661}$, exit code `0`).

---

## 3. Lean 4 Theorem & Transitive Axiom Audit Table (`formal/Holdout623.lean`)

Every exported theorem in `formal/Holdout623/` uses **only** a subset of Lean 4's three standard foundational axioms `{propext, Classical.choice, Quot.sound}` (`Classical.choice` enters via Mathlib's `omega` / `Turing` infrastructure where used; 6 theorems are purely constructive `{propext, Quot.sound}`).

| # | Lean Theorem Name | Module | `#print axioms` Closure |
|---|---|---|---|
| 1 | `Holdout623.stateInv_reachable` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `Holdout623.reachable_H_odd` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `Holdout623.isHalt_target_iff_reaches_odd_A_rem` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `Holdout623.isDoesNotHalt_target_iff_forall_odd_A_rem` | `StateInvariant.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `Holdout623.highLevel_reachable_a_even` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `Holdout623.is_valid_even_acceleration` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `Holdout623.isHalt_iff_even_acceleration` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `Holdout623.isDoesNotHalt_iff_even_acceleration` | `Parity.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `Holdout623.evenNext_halt_two_steps_witness` | `Parity.lean` | `propext`, `Quot.sound` |
| 10 | `Holdout623.evalA_eq_none_iff` | `Shield.lean` | `propext`, `Quot.sound` |
| 11 | `Holdout623.drainB_ne_none_of_shield` | `Shield.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 12 | `Holdout623.highLevelNext_eq_none_corridor` | `Shield.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `Holdout623.highLevelNext_mass_strict_mono` | `Lyapunov.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `Holdout623.highLevelNext_acyclic` | `Lyapunov.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `Holdout623.isCryptid_623` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `Holdout623.isHalt_568_iff_623` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `Holdout623.isDoesNotHalt_568_iff_623` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `Holdout623.is_closed_pattern_set_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `Holdout623.has_collatz_reduction_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `Holdout623.isCryptid_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `Holdout623.is_valid_highLevel_acceleration_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `Holdout623.is_valid_even_acceleration_568` | `Sibling568.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `Holdout623.evenNext_mass_strict_mono` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 24 | `Holdout623.garden_of_eden_ten_halting_states` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `Holdout623.no_halt_below_googol` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `Holdout623.evenNext_reachesIn_mass_bound` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 27 | `Holdout623.exact_backward_basin_le_100` | `Cascade.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `Holdout623.drainB_d_add` | `Transducer.lean` | `propext`, `Quot.sound` |
| 29 | `Holdout623.drainB_eq_none_iff_zero` | `Transducer.lean` | `propext`, `Quot.sound` |
| 30 | `Holdout623.drainB_shift_a` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `Holdout623.evenNext_cascade_even_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `Holdout623.evenNext_cascade_odd_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `Holdout623.evenNext_turnaround_even_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `Holdout623.evenNext_turnaround_odd_shift` | `Transducer.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `Holdout623.RelatedCryptids.isCryptid_746` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `Holdout623.RelatedCryptids.even_b_step_746` | `RelatedCryptids.lean` | `propext`, `Quot.sound` |
| 37 | `Holdout623.RelatedCryptids.isHalt_746_iff_reaches_expTarget` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `Holdout623.RelatedCryptids.isDoesNotHalt_746_iff_avoids_expTarget` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `Holdout623.RelatedCryptids.isCryptid_644` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `Holdout623.RelatedCryptids.odd_d_step_644` | `RelatedCryptids.lean` | `propext`, `Quot.sound` |
| 41 | `Holdout623.RelatedCryptids.reload_safe_644` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `Holdout623.RelatedCryptids.isHalt_644_iff_reaches_base4Target` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `Holdout623.RelatedCryptids.isDoesNotHalt_644_iff_avoids_base4Target` | `RelatedCryptids.lean` | `propext`, `Classical.choice`, `Quot.sound` |

---

## 4. Machine-Chain Soundness Checklist

1. **Exact Machine Identity**:
   - `#623`: `BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.target` (`load_rle_machine% "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA"`).
   - `#568`: `Holdout623.machine568.toBB` (`load_rle_machine% "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC"`).
   - `#746`: `BusyBeaver.M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA.target`.
   - `#644`: `BusyBeaver.M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE.target`.
2. **Blank-Tape Initial Configuration**: All machine-level theorems refer to upstream `init []` via `IsHalt` / `IsDoesNotHalt` in `BusyBeaver/Basic.lean`.
3. **Unbroken Verified Chain**: Every accelerated reduction theorem (`is_valid_even_acceleration`, `is_valid_even_acceleration_568`, `isDoesNotHalt_746_iff_avoids_expTarget`, `isDoesNotHalt_644_iff_avoids_base4Target`) connects directly to `IsHalt` and `IsDoesNotHalt` through `IsValidAcceleration` without modifying any upstream definition.
