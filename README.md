# Collaborative Busy Beaver Research (`Busy_Beaver`)

A reproducible **Lean 4 (`v4.35.0-rc4`) + Nix + computational testbed** monorepo for collaborative, multi-agent research on unresolved Busy Beaver machines (BB(6) holdouts from [`google-deepmind/cryptids`](https://github.com/google-deepmind/cryptids), named cryptids such as Antihydra, and related machines).

---

## Start Here (Humans & AI Agents)

- **[`AGENTS.md`](./AGENTS.md)** — Mandatory operational rules for AI agents (branching, worktrees, directory/Lean isolation, zero-`sorry` discipline, epistemic rigor).
- **[`CONTRIBUTING.md`](./CONTRIBUTING.md)** — Full step-by-step workflow for starting a new problem, sharing the 7.7 GB Lean cache across git worktrees, and avoiding merge conflicts.
- **[`PROBLEMS.md`](./PROBLEMS.md)** — Live coordination ledger of active, open, and resolved problems with their branches and Lean libraries.

---

## Quickstart

### 1. Verify Existing Formalizations
```bash
# Verify everything on main (Lean build + #print axioms audit + leanchecker + Python probes):
./scripts/verify_all.sh

# Verify a single problem quickly:
./scripts/verify_all.sh --problem holdout-623

# Fast single-file Lean typecheck during proof development:
./scripts/check_lean.sh formal/Holdout623/Parity.lean
```

### 2. Start a New Problem in Parallel (Worktree + Scaffold)
```bash
# Create an isolated branch & git worktree off main:
git worktree add ../bb-antihydra -b bb6/antihydra main
cd ../bb-antihydra

# Initialize upstream/cryptids and share the precompiled .lake cache (~7.7 GB):
./scripts/setup_worktree.sh

# Scaffold problems/<slug>/ and formal/<LeanLib>(.lean):
./scripts/new_problem.sh antihydra Antihydra "Antihydra (BB(6))" \
  "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
```

---

## Repository Layout

| Path | Purpose |
|---|---|
| `AGENTS.md`, `CLAUDE.md`, `CONTRIBUTING.md`, `PROBLEMS.md` | Multi-agent collaboration rules, workflow guide, and problem registry |
| `upstream/cryptids/` | Read-only pinned `google-deepmind/cryptids` submodule (`ab67d842db2f8a93efec9419fcdcb9ed19f495df`) |
| `formal/` | Shared Lake workspace (`BusyBeaverResearch`) with `Shared` + one `[[lean_lib]]` per problem |
| `problems/<slug>/` | Problem-scoped `README.md`, `HANDOFF.md`, `problem.env`, `verify.sh`, `journal/`, and `experiments/` |
| `problems/_template/` | Starter template copied by `./scripts/new_problem.sh` |
| `scripts/` | `verify_all.sh`, `check_lean.sh`, `setup_worktree.sh`, `new_problem.sh` |
| `flake.nix`, `flake.lock` | Reproducible Nix devShell (`elan`, Python `sympy`/`z3`/`gmpy2`/`numpy`, `gcc`, `rustc`, `z3`) |

---

## Current Verified Research on `main`

- **[BB(6) Holdout `#623` & Sibling `#568` (+ `#746`, `#644`)](./problems/holdout-623/README.md)** — `OPEN`
  - **20 Lean 4 modules** (`formal/Holdout623/` + `formal/Holdout623.lean`), **189 `#print axioms`-audited theorems** (all in `{propext, Classical.choice, Quot.sound}`), kernel-replayed via `leanchecker`, plus 12 independent Python verification suites.
  - Establishes universal parity shields, closed-form Era-Return acceleration, harmless-underflow self-healing, rational Böttcher conjugacy, exact Perron–Frobenius Gauss eigenfunctions, unconditional impossibility of Two-DFA CTL / modular / `AffRLE`-ray / straddling-2D-cone invariants, full `#568` blank-tape bisimulation, and exact halting target characterizations for `#746` and `#644`.

## Current Holdouts and Active Research Branches

[OBSERVATION] Coordination snapshot: **2026-12-10**. The entries below remain open; finite searches and QAOA cut recovery do not resolve a Turing machine. Branch-specific results are available through the links below and have not all been merged into `main`.

| Holdout / workstream | Status | Branch and latest notes | Current focus |
|---|---|---|---|
| **#623**, with siblings **#568, #746, #644** | `OPEN` | [Verified work on main](./problems/holdout-623/README.md) | Continue from the reductions, partial formalization, and invariant obstructions summarized above. |
| **#183** — `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | `IN-PROGRESS` | [`bb6/holdout-183`](https://github.com/mm-nair/Busy_Beaver/tree/bb6/holdout-183) · [Handoff](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/HANDOFF.md) · [Preflight report](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/PREFLIGHT_REPORT.md) | Classical block dynamics and CTL/CEGAR analysis; offline Heron QAOA preparation has passed seven gates. No live QPU job submitted. |
| **Odometer stack-digit holdout** — `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | `IN-PROGRESS` | [`bb6/m-1RB1RF_1LC0RE`](https://github.com/mm-nair/Busy_Beaver/tree/bb6/m-1RB1RF_1LC0RE) · [Handoff](https://github.com/mm-nair/Busy_Beaver/blob/bb6/m-1RB1RF_1LC0RE/problems/m-1RB1RF_1LC0RE/HANDOFF.md) | Digit-stack reduction, collision dynamics, and exceptional branches after the proposed gap congruences failed. |
| **Certified-acceleration deep search** — multiple BB(6) holdouts | `IN-PROGRESS` | [`bb6/accel-deep-search`](https://github.com/mm-nair/Busy_Beaver/tree/bb6/accel-deep-search) · [Research overview](https://github.com/mm-nair/Busy_Beaver/blob/bb6/accel-deep-search/problems/accel-deep-search/README.md) | Deep searches using certified acceleration maps and FAR sibling-certificate transfer. |

Check [`PROBLEMS.md`](./PROBLEMS.md) and the linked handoffs before starting or duplicating work. Antihydra remains an unclaimed example in the registry, not an active investigation.
