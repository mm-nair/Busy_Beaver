# Contributing & Multi-Agent Workflow Guide

This guide explains how humans and AI agents collaborate harmoniously on different Busy Beaver problems in this repository without merge conflicts, broken builds, or duplicated effort.

---

## 1. Repository Architecture

```text
Busy_Beaver/
├── AGENTS.md                   # Mandatory rules for all AI agents
├── CLAUDE.md                   # Entrypoint for Claude Code agents
├── CONTRIBUTING.md             # This workflow & collaboration guide
├── PROBLEMS.md                 # Shared registry of active/open/resolved problems & branches
├── README.md                   # Repository overview & quickstart
├── flake.nix / flake.lock      # Shared reproducible Nix devShell (Lean, Python, GCC, Rust, Z3)
├── upstream/
│   └── cryptids/               # READ-ONLY google-deepmind/cryptids submodule (pinned)
├── scripts/
│   ├── setup_worktree.sh       # Initializes submodule & shares 7.7 GB upstream/.lake cache
│   ├── new_problem.sh          # Scaffolds problems/<slug>/ and formal/<LeanLib>(.lean)
│   ├── check_lean.sh           # Fast single-file Lean 4 typecheck helper
│   └── verify_all.sh           # Modular verification suite (all problems or --problem <slug>)
├── formal/                     # Single shared Lake package (`BusyBeaverResearch`)
│   ├── lakefile.toml           # One [[lean_lib]] per problem + `Shared`
│   ├── lake-manifest.json
│   ├── lean-toolchain          # leanprover/lean4:v4.35.0-rc4
│   ├── Shared.lean             # Reusable cross-problem Lean helpers
│   ├── Holdout623.lean         # Root import & `#print axioms` audit for Holdout #623
│   └── Holdout623/             # Lean modules for Holdout #623 (+ #568, #746, #644)
└── problems/
    ├── _template/              # Starter template copied by scripts/new_problem.sh
    └── holdout-623/            # Problem-scoped docs, journal, experiments, and verify.sh
```

### Why One `formal/` Lake Workspace + Separate `problems/<slug>/`?
- **Shared `.olean` cache**: `upstream/cryptids` + Mathlib builds to ~7.7 GB. Keeping one Lake package in `formal/` lets every problem library (`Holdout623`, `Holdout183`, `Antihydra`, etc.) import `BusyBeaver.*` immediately with zero duplicate compilation.
- **Per-problem build isolation**: Running `lake build Holdout183` or `./scripts/verify_all.sh --problem holdout-183` compiles and checks *only* `Holdout183`, leaving all other libraries untouched.
- **Minimal merge conflicts**: Because every problem owns its own `problems/<slug>/` directory, `problems/<slug>/verify.sh`, `formal/<LeanLib>.lean`, and `formal/<LeanLib>/`, parallel branches almost never touch the same files.

---

## 2. Branching & Naming Strategy

Every workstream uses one deterministic, list-independent naming convention:

| Branch Pattern | Directory | Lean Library | Purpose | Example |
|---|---|---|---|---|
| `main` | — | — | Always-verified shared trunk (all checks pass) | `main` |
| `bb<n>/m-<prefix>` | `problems/m-<prefix>/` | `M<Prefix>` (`---` $\to$ `HHH`, no `_`) | Single BB($n$) machine (or twin pair); use 2 rows `RowA_RowB`, or 3 rows if 2 rows collide | `bb6/m-1RB1LF_1LC1RD`, `bb6/m-1RB0LB_1RC0LA_1LB0RD` |
| `bb<n>/<cryptid>` | `problems/<cryptid>/` | `<Cryptid>` | Famous universally-named cryptid | `bb6/antihydra`, `bb6/bigfoot` |
| `search/<slug>` | `problems/search-<slug>/` and/or `hpc/jobs/<snake_slug>/` | `Search<Name>` *(optional)* | Multi-machine sweeps, surveys, or batch/HPC decider engines | `search/bb6-survey-151-510`, `search/bb6-macro-rle-decider` |
| `shared/<slug>` | `formal/Shared/` | `Shared` | Reusable cross-problem Lean lemmas | `shared/rle-tactics` |
| `infra/<slug>` | scripts / docs | — | Repo tooling, scripts, or documentation | `infra/ci-verify` |
| `archive/<slug>` | branch-only | — | Off-main archived experiments / side-quests | `archive/qaoa-study` |

> **Why `m-<prefix>` instead of `holdout-<number>`?** Different datasets (`bbchallenge`, `upstream/cryptids`, `BB6_holdouts_515.txt`, `BB6_unsolved_511.txt`) assign conflicting numbers to the same machine (for instance, `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` is ID `318` in `BB6_holdouts_515` and line `315` in `BB6_unsolved_511`). Naming by canonical TM prefix eliminates numbering collisions forever. Record all numeric aliases and twins in [`PROBLEMS.md`](./PROBLEMS.md) and `problems/<slug>/journal/problem.md`.
>
> **Grandfathered legacy names**: Already-merged `holdout-623`, `holdout-116`, `accel-deep-search`, `m-1RB1RF_1LC0RE` (`Odom1RB1RF`), `m-1RB0RE_1LC0RA` (`M1RB0RE`), and archived remote branch `origin/bb6/holdout-183` are kept as-is to avoid breaking audited Lean proofs and external links.

### Branch Lifecycle & Hygiene
1. Always branch new work off up-to-date `main`.
2. Keep one branch focused on **one machine** (or tightly coupled twin pair) or **one multi-machine search campaign**. Never mix unrelated machines on the same branch.
3. Merge verified milestones back to `main` only after `./scripts/verify_all.sh` passes completely.
4. **Delete branches immediately after merging** (`git branch -d <branch>` and `git push origin --delete <branch>`). `origin` should only ever contain `main`, actively-developed unmerged work, and explicit `ARCHIVED` branches.
5. **Never push empty placeholder branches** (0 commits ahead of `main`) — list unclaimed targets in [`PROBLEMS.md`](./PROBLEMS.md) instead.
6. **Never push tool/harness-generated branch names** (`t3/*`, `codex/*`, `claude/*`) to `origin`; rename to a canonical prefix above before pushing.

---

## 3. Working in Parallel with Git Worktrees

When multiple agents run simultaneously on the same machine, **never share one working directory**. Give each agent its own git worktree:

```bash
# From the main checkout:
git worktree add ../bb-m-1RB1LF_1LC1RD -b bb6/m-1RB1LF_1LC1RD main
cd ../bb-m-1RB1LF_1LC1RD

# Initialize upstream/cryptids and symlink the 7.7 GB .lake cache:
./scripts/setup_worktree.sh
```

When the branch is merged and no longer needed:
```bash
git worktree remove ../bb-m-1RB1LF_1LC1RD
git branch -d bb6/m-1RB1LF_1LC1RD
```

---

## 4. Starting a New Problem (Step-by-Step)

Suppose an agent is taking on **BB(6) Holdout #183** or **Antihydra**:

1. **Check coordination state**:
   - Inspect [`PROBLEMS.md`](./PROBLEMS.md) and `git branch -a` to confirm nobody else is already actively working on it (or to pick up their existing branch).
2. **Create a branch (and worktree if running concurrently)**:
   ```bash
   git checkout -b bb6/antihydra main
   ```
3. **Scaffold isolated directories**:
   ```bash
   ./scripts/new_problem.sh antihydra Antihydra \
     "Antihydra (BB(6))" "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
   ```
   This creates:
   - `problems/antihydra/` (`README.md`, `HANDOFF.md`, `problem.env`, `verify.sh`, `journal/`, `experiments/`)
   - `formal/Antihydra.lean` and `formal/Antihydra/`
4. **Register the Lean library** by appending at the **bottom** of `formal/lakefile.toml`:
   ```toml
   [[lean_lib]]
   name = "Antihydra"
   ```
   *(Optional: also add `"Antihydra"` to `defaultTargets` when ready to merge to `main`.)*
5. **Update [`PROBLEMS.md`](./PROBLEMS.md)** with your problem row (slug, TM spec, branch, Lean library, status).
6. **Verify the empty scaffold builds cleanly**:
   ```bash
   ./scripts/verify_all.sh --problem antihydra
   ```

---

## 5. Development, Fast Lean Iteration & Verification

### Entering the Environment
All tools (`python3` with `sympy`/`z3`/`gmpy2`/`numpy`, `gcc`, `rustc`, `cargo`, `z3`, `elan`, `rg`, `jq`) are provided by the Nix flake:
```bash
nix develop
```

### Fast Single-File Lean Checking
Avoid running full `lake build` or `leanchecker` on every tactic tweak. Use:
```bash
./scripts/check_lean.sh formal/<LeanLib>/<Module>.lean
```
Once a module passes `check_lean.sh`, compile its `.olean` with `nix develop -c bash -c 'cd formal && lake build <LeanLib>.<Module>'` so downstream modules can import it.

### Verification Commands
```bash
# Verify a single problem (fast, recommended while iterating on a problem branch):
./scripts/verify_all.sh --problem holdout-623

# Verify only Lean (skip Python/C probes):
./scripts/verify_all.sh --problem holdout-623 --skip-probes

# Verify a single Lean library directly:
./scripts/verify_all.sh --lean-lib Shared

# Full repository verification (required before merging to main):
./scripts/verify_all.sh

# Clean rebuild or full transitive kernel replay:
./scripts/verify_all.sh --clean
./scripts/verify_all.sh --fresh-checker
```

---

## 6. Minimizing Merge Conflicts Across Concurrent Branches

Only **two** shared files are commonly touched when adding a new problem:
1. `formal/lakefile.toml` — Always **append** your `[[lean_lib]]` block at the bottom of the file.
2. `PROBLEMS.md` — Always **append** your row to the appropriate table (or update only your own problem's row).

Do **not**:
- Edit `scripts/verify_all.sh` to add problem-specific probes — put them in `problems/<slug>/verify.sh` instead!
- Put files in the repository root or in another problem's `problems/<other>/` or `formal/<Other>/` directory.
- Commit build caches, `__pycache__/`, or large binary/JSON artifacts (put temporary checkpoints in `/tmp/` or `scratch/`).

---

## 7. Sharing Reusable Lemmas (`formal/Shared/`)

If you prove a general lemma useful across multiple Busy Beaver machines (e.g., generic Collatz acceleration wrappers, RLE list helpers, or parity/modular arithmetic lemmas):
1. Prefer opening a small, focused PR on a `shared/<topic>` branch (or cleanly isolating it in `formal/Shared/<Module>.lean` + re-exporting and `#print axioms`-auditing it in `formal/Shared.lean`).
2. Keep `formal/Shared/` free of machine-specific imports so any problem can `import Shared` cheaply.

---

## 8. Pre-Merge Checklist

Before merging any problem branch into `main`:
- [ ] `git status` shows no stray scratch files, binaries, or untracked artifacts.
- [ ] `git -C upstream/cryptids status --porcelain` is empty at the pinned commit.
- [ ] Every exported Lean theorem is `#print axioms`-audited in `formal/<LeanLib>.lean` and `MIN_AXIOM_AUDITS` in `problems/<slug>/problem.env` matches.
- [ ] `./scripts/verify_all.sh --problem <slug>` passes with exit code `0`.
- [ ] Rebased on or merged with latest `main`, and full `./scripts/verify_all.sh` passes with exit code `0`.
- [ ] `problems/<slug>/README.md`, `problems/<slug>/HANDOFF.md`, `problems/<slug>/journal/`, and `PROBLEMS.md` accurately reflect the verified state with proper epistemic status tags.
