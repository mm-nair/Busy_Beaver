# Verification Log & Audit Protocol

## 1. Environment & Upstream Baseline Verification
- **OS / Hardware**: NixOS Linux, 20-thread Intel i9-10850K, 62 GiB RAM.
- **Nix Environment**: `/mnt/harddrive/Projects/Scraps/Busy_Beaver/flake.nix` (`flake.lock` pinned).
- **Lean Toolchain**: `leanprover/lean4:v4.35.0-rc4` (exact match with `upstream/cryptids/lean-toolchain`).
- **Upstream Commit**: `https://github.com/google-deepmind/cryptids` at `ab67d842db2f8a93efec9419fcdcb9ed19f495df` (`git status` clean, unmodified).
- **Upstream Build Verification**:
  - Command: `lake build BusyBeaver.BB6.Accelerations.FixedArityReduction.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA`
  - Result: Exit 0 (`3266/3266` jobs).
- **Research Formal Package Setup**:
  - Package: `/mnt/harddrive/Projects/Scraps/Busy_Beaver/formal/` (`Holdout623`) requiring `Cryptids` via `path = "../upstream/cryptids"`.
  - Smoke Build: `lake build` in `formal/` exited 0 (`3271/3271` jobs).

---

## 2. Independent Simulator Cross-Checks (`experiments/sim_623.py`)
- Cross-checked recursive `evalA_spec` vs closed-form 3-adic `evalA_fast` across $9,000$ inputs $(a, k, m) \in [0,14] \times [0,599] \times \{7\}$: **100% exact match**.
- Cross-checked raw Turing machine simulator on `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` over $500,000$ raw steps from blank tape against `highLevelNext`:
  - Raw step 66 reaches `D(0, 7)` (`highLevelStart`).
  - Every `highLevelNext` output matches the exact raw TM $D(a, d)$ visits (with raw step 353 visiting intermediate $D(10, 0) = D_{\mathrm{cfg}}(10,0,0,1)$ inside `B1` en route to $D(6, 14)$ at step 639, followed by $D(2, 42)$ at step 3453, $D(132, 6)$ at step 7796, $D(120, 29)$ at step 9568, $D(86, 101)$ at step 55538, $D(14, 267)$ at step 318020).

---

## 3. Lean 4 Theorem & Axiom Audit Table

Every theorem formalized in `formal/Holdout623/` must satisfy:
1. Zero `sorry` / `admit` / `sorryAx`.
2. Zero custom axioms or modifications to `upstream/cryptids`.
3. `#print axioms` inspected and recorded below (constructive proofs should depend at most on `propext` and `Quot.sound`, or standard `Classical.choice` if needed).

| Theorem ID | Lean Name | File | Build Status | Transitive Axioms (`#print axioms`) |
|---|---|---|---|---|
| `THM-STATE-INV` | `Holdout623.stateInv_reachable` | `formal/Holdout623/StateInvariant.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-H-ODD` | `Holdout623.reachable_H_odd` | `formal/Holdout623/StateInvariant.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-MACHINE-HALT-ODD-A_REM` | `Holdout623.isHalt_target_iff_reaches_odd_A_rem` | `formal/Holdout623/StateInvariant.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-MACHINE-NONHALT-ODD-A_REM` | `Holdout623.isDoesNotHalt_target_iff_forall_odd_A_rem` | `formal/Holdout623/StateInvariant.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-PARITY-A` | `Holdout623.highLevel_reachable_a_even` | `formal/Holdout623/Parity.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-EVEN-REDUCTION` | `Holdout623.is_valid_even_acceleration` | `formal/Holdout623/Parity.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-EVEN-NONHALT-IFF` | `Holdout623.isDoesNotHalt_iff_even_acceleration` | `formal/Holdout623/Parity.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-EVALA-HALT-IFF` | `Holdout623.evalA_eq_none_iff` | `formal/Holdout623/Shield.lean` | **Verified** (`lake build` exit 0) | `propext`, `Quot.sound` |
| `THM-DRAINB-SHIELD` | `Holdout623.drainB_ne_none_of_shield` | `formal/Holdout623/Shield.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-HALT1-CORRIDOR` | `Holdout623.highLevelNext_eq_none_corridor` | `formal/Holdout623/Shield.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `THM-STRICT-LYAPUNOV` | `Holdout623.highLevelNext_mass_strict_mono` | `formal/Holdout623/Lyapunov.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
| `COR-NO-PERIODIC-CYCLES` | `Holdout623.highLevelNext_acyclic` | `formal/Holdout623/Lyapunov.lean` | **Verified** (`lake build` exit 0) | `propext`, `Classical.choice`, `Quot.sound` |
