# Collaborative Busy Beaver Research (`Busy_Beaver`)

A reproducible **Lean 4 (`v4.35.0-rc4`) + Nix + computational testbed** monorepo for collaborative, multi-agent research on unresolved Busy Beaver machines (BB(6) holdouts from [`google-deepmind/cryptids`](https://github.com/google-deepmind/cryptids), named cryptids such as Antihydra, and related machines).

---

## Start Here (Humans & AI Agents)

- **[`AGENTS.md`](./AGENTS.md)** — Mandatory operational rules for AI agents (canonical naming, branch hygiene, worktrees, directory/Lean isolation, zero-`sorry` discipline, epistemic rigor).
- **[`CONTRIBUTING.md`](./CONTRIBUTING.md)** — Full step-by-step workflow for starting a new problem or search campaign, sharing the 7.7 GB Lean cache across git worktrees, and avoiding merge conflicts.
- **[`PROBLEMS.md`](./PROBLEMS.md)** — Live coordination ledger of all single-machine investigations, multi-machine sweeps/deciders, and unclaimed targets.
- **[`hpc/README.md`](./hpc/README.md)** — UW Hyak Klone HPC workflow, cluster etiquette, and turnkey Slurm decider jobs.

---

## Quickstart

### 1. Verify Existing Formalizations
```bash
# Verify everything on main (Lean build + #print axioms audit + leanchecker + Python probes):
./scripts/verify_all.sh

# Verify a single problem quickly:
./scripts/verify_all.sh --problem m-1RB1LF_1LC1RD

# Fast single-file Lean typecheck during proof development:
./scripts/check_lean.sh formal/M1RB1LF1LC1RD/MacroRules.lean
```

### 2. Start a New Problem in Parallel (Worktree + Scaffold)
```bash
# Create an isolated canonical branch & git worktree off main:
git worktree add ../bb-m-1RB1LA_1LC1RD -b bb6/m-1RB1LA_1LC1RD main
cd ../bb-m-1RB1LA_1LC1RD

# Initialize upstream/cryptids and share the precompiled .lake cache (~7.7 GB):
./scripts/setup_worktree.sh

# Scaffold problems/<slug>/ and formal/<LeanLib>(.lean):
./scripts/new_problem.sh m-1RB1LA_1LC1RD M1RB1LA1LC1RD "BB(6) m-1RB1LA_1LC1RD" \
  "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---"
```

---

## Repository Layout

| Path | Purpose |
|---|---|
| `AGENTS.md`, `CLAUDE.md`, `CONTRIBUTING.md`, `PROBLEMS.md` | Multi-agent collaboration rules, canonical naming/branch guide, and problem registry |
| `upstream/cryptids/` | Read-only pinned `google-deepmind/cryptids` submodule (`ab67d842db2f8a93efec9419fcdcb9ed19f495df`) |
| `formal/` | Shared Lake workspace (`BusyBeaverResearch`) with `Shared` + one `[[lean_lib]]` per formalized problem |
| `problems/m-<prefix>/` | Single-machine `README.md`, `HANDOFF.md`, `journal/`, `experiments/` (+ `problem.env`/`verify.sh` when Lean-formalized) |
| `problems/search-<slug>/` | Multi-machine survey & structural-screening reports |
| `problems/_template/` | Starter template copied by `./scripts/new_problem.sh` |
| `hpc/` | UW Hyak Klone HPC guide and turnkey C++/Slurm decider packages (`hpc/jobs/<snake_slug>/`) |
| `scripts/` | `verify_all.sh`, `check_lean.sh`, `setup_worktree.sh`, `new_problem.sh` |
| `flake.nix`, `flake.lock` | Reproducible Nix devShell (`elan`, Python `sympy`/`z3`/`gmpy2`/`numpy`, `gcc`, `rustc`, `z3`) |

---

## Verified Research Consolidated on `main` (2026-12-14)

All active research and **307 `#print axioms`-audited Lean 4 theorems** (kernel-replayed via `leanchecker`, all strictly within `{propext, Classical.choice, Quot.sound}`) are consolidated on `main`:

| Workstream | Status | Lean Theorems | Highlights |
|---|---|---|---|
| **[`m-1RB0RE_1LC0RA`](./problems/m-1RB0RE_1LC0RA/README.md)** (`#431` Junk-Stack Bouncer) | `IN-PROGRESS` | **28** (`M1RB0RE`) | Primary pure-combinatorial non-halt target; 13 Lean modules closing the `y=2` stack/level invariant. |
| **[`m-1RB1LF_1LC1RD`](./problems/m-1RB1LF_1LC1RD/README.md)** (`#10` + twin `#72`) | `IN-PROGRESS` | **6** (`M1RB1LF1LC1RD`) | Nested-token macro stack; audited `BusyBeaver.Cert` absorb/merge lemmas + Python `Cert` mirror & SAT CTL suite. |
| **[`holdout-623`](./problems/holdout-623/README.md)** (`#623`, `#568`, `#746`, `#644`) | `OPEN` | **189** (`Holdout623`) | Parity shield, Era-Return map, Böttcher/telescoping, Two-DFA CTL / AffRLE / cone impossibilities, `#568` bisimulation. |
| **[`accel-deep-search`](./problems/accel-deep-search/README.md)** (SOBC & 515 holdouts) | `OPEN` | **47** (`AccelDeepSearch`) | Exact halting criteria for S2 (`#391`) & S4 (`#660`), Lean proof SOBC survives eras 1–2 (`> 10^(2.9×10^23)` steps). |
| **[`holdout-116`](./problems/holdout-116/README.md)** (`#116`) | `OPEN` | **35** (`Holdout116`) | Exact `isHalt_iff_odd_chain_start` reduction across 5 Lean modules. |
| **[`m-1RB1RF_1LC0RE`](./problems/m-1RB1RF_1LC0RE/README.md)** (Odometer Stack-Digit) | `OPEN` | **2** (`Odom1RB1RF`) | Digit-stack equivalence + arbitrarily delayed halting; gap-congruence falsified at interaction 124,075. |
| **[`m-1RB0LB_1RC0LA_1LB0RD`](./problems/m-1RB0LB_1RC0LA_1LB0RD/README.md)** (`#318` + twin `#140`) | `OPEN` | — *(research)* | Confirmed unbounded-depth recursive stack cryptid (`m = 3 -> 5 -> 7 -> ... -> 136+`) with live raw-TM halting/wall-breaking hazards. |
| **[`search-bb6-survey-151-510`](./problems/search-bb6-survey-151-510/README.md)** & **[`hpc/jobs/`](./hpc/README.md)** | `OPEN` | — *(sweeps/HPC)* | 359-machine structural screen (identifying iterated lexicographic counter `#167`) + verified C++ mega/macro-RLE deciders (`1.72×10^14` exact steps on `#269`). |

See [`PROBLEMS.md`](./PROBLEMS.md) for the complete registry, aliases, and unclaimed targets. The only non-`main` branch retained on `origin` is the archived QAOA preflight study [`origin/bb6/holdout-183`](https://github.com/mm-nair/Busy_Beaver/tree/bb6/holdout-183).
