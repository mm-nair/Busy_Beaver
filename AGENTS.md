# Agent Rules & Collaborative Protocol (`Busy_Beaver`)

This repository is a **multi-agent collaborative Busy Beaver research monorepo** built on Lean 4 (`v4.35.0-rc4`), Nix, and the pinned [`google-deepmind/cryptids`](https://github.com/google-deepmind/cryptids) library (`upstream/cryptids`). Multiple agents work concurrently on different machines (e.g., BB(6) Holdout `#623`, Holdout `#183`, `Antihydra`, unnumbered holdouts, or BB(7) machines).

Follow these rules strictly so all agents can work in parallel without stepping on each other or corrupting verified proofs.

---

## 1. Branch & Worktree Isolation (Mandatory)

1. **Never commit research-in-progress directly to `main`.** `main` is the always-verified trunk.
2. **One problem per branch.** Use the standard branch naming scheme:
   - Numbered BB(6) holdout: `bb6/holdout-<id>` (e.g., `bb6/holdout-623`, `bb6/holdout-183`)
   - Unnumbered BB(6) holdout: `bb6/m-<tm-prefix>` (e.g., `bb6/m-1RB1RF_1LC0RE`)
   - Named cryptid: `bb6/<name>` (e.g., `bb6/antihydra`, `bb6/bigfoot`)
   - Other BB($n$) target: `bb<n>/<slug>`
   - Shared tooling, docs, or `formal/Shared/` lemmas: `infra/<slug>` or `shared/<slug>`
3. **Check [`PROBLEMS.md`](./PROBLEMS.md) and `git branch -a` before starting** so two agents do not duplicate the same machine unintentionally. If collaborating on the same machine, coordinate via its branch and `problems/<slug>/HANDOFF.md`.
4. **Use git worktrees for concurrent agents — and run `./scripts/setup_worktree.sh` immediately** after creating a worktree:
   ```bash
   git worktree add ../bb-holdout-183 -b bb6/holdout-183 main
   cd ../bb-holdout-183
   ./scripts/setup_worktree.sh
   ```
   `setup_worktree.sh` initializes `upstream/cryptids` locally and symlinks the main checkout's precompiled `upstream/cryptids/.lake` cache (~7.7 GB of Mathlib + Cryptids `.olean`s), avoiding 20+ minute rebuilds and multi-GB disk duplication.

---

## 2. Directory & Lean Namespace Isolation

Keep every problem strictly inside its own directories so parallel branches merge cleanly without conflicts:

- **Research artifacts, scripts, journal, handoff**: `problems/<slug>/`
  - `problems/<slug>/problem.env` — declares `PROBLEM_SLUG`, `LEAN_LIB`, and `MIN_AXIOM_AUDITS`
  - `problems/<slug>/README.md` — concise summary & theorem index
  - `problems/<slug>/HANDOFF.md` — active agent handoff notes (updated every session)
  - `problems/<slug>/verify.sh` — fast, deterministic Python/C cross-check hook
  - `problems/<slug>/journal/` — `problem.md`, `conjectures.md`, `failed_approaches.md`, `results.md`
  - `problems/<slug>/experiments/` — reproducible probes & simulator scripts
- **Lean 4 formalization**: `formal/<LeanLib>.lean` + `formal/<LeanLib>/*.lean`
  - Register a dedicated `[[lean_lib]] name = "<LeanLib>"` at the **bottom** of `formal/lakefile.toml` (append-only to minimize merge conflicts).
  - **Never** add theorems for Machine B inside Machine A's Lean library (e.g., do not put another holdout inside `formal/Holdout623/`).
  - Promote a lemma into `formal/Shared/` only when it is genuinely problem-agnostic and useful across multiple machines.
- **Bootstrap new problems cleanly** with:
  ```bash
  ./scripts/new_problem.sh <slug> <LeanLib> "<Display Title>" "<TM Spec>"
  ```

---

## 3. Read-Only Upstream Submodule

- `upstream/cryptids/` is pinned at commit `ab67d842db2f8a93efec9419fcdcb9ed19f495df`.
- **Never edit, patch, or commit inside `upstream/cryptids/`.** `./scripts/verify_all.sh` fails if `upstream/cryptids` has any local modifications or wrong commit.

---

## 4. Strict Lean 4 & Verification Rules

1. **Zero forbidden tokens anywhere in `formal/`**:
   - Never use `sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, or line-initial `axiom` anywhere in `formal/` — **not even inside Lean comments or docstrings**, because `./scripts/verify_all.sh` scans all `.lean` files under `formal/` with a strict regex.
2. **Import discipline**:
   - Inside `formal/<LeanLib>/*.lean`, **never** `import Mathlib.*` directly; import `BusyBeaver.*`, `Shared.*`, or `<LeanLib>.*` (which transitively expose Mathlib cleanly without package-resolution issues).
3. **Axiom auditing**:
   - Every exported theorem must have a `#print axioms <TheoremName>` line in `formal/<LeanLib>.lean`.
   - Transitive axiom closure must be a subset of `{propext, Classical.choice, Quot.sound}`.
   - Keep `MIN_AXIOM_AUDITS` in `problems/<slug>/problem.env` up to date as theorem count grows so audits can never silently regress.
4. **Toolchain & commands**:
   - Python/GCC/Rust/Z3/Lake live inside the Nix devShell (`nix develop`).
   - Fast single-file Lean typecheck (~12–20s on warm cache, avoids full Lake overhead):
     ```bash
     ./scripts/check_lean.sh formal/<LeanLib>/<Module>.lean
     ```
   - Full problem verification (required before committing milestones or opening a PR):
     ```bash
     ./scripts/verify_all.sh --problem <slug>
     ```
   - Full repository verification (required before merging to `main`):
     ```bash
     ./scripts/verify_all.sh
     ```

---

## 5. Epistemic Rigor & Anti-Hallucination Rules

1. **Always tag mathematical claims** in journals, READMEs, and handoffs:
   - `[UPSTREAM-VERIFIED]` — kernel-checked in `upstream/cryptids` or verified external proof (`busycoq`).
   - `[OBSERVATION]` — finite computational run; never treated as universal.
   - `[CONJECTURE]` — candidate universal statement surviving initial falsification.
   - `[FALSIFIED]` — refuted with a concrete counterexample (assign a `FAIL-*` ID).
   - `[INFORMAL-PROOF]` — complete hand/symbolic proof awaiting Lean verification.
   - `[LEAN-LEMMA]` — compiled & `#print axioms`-audited intermediate theorem in `formal/`.
   - `[LEAN-MACHINE-THEOREM]` — end-to-end Lean theorem proved directly about the original Turing machine via an unbroken verified chain.
2. **Cross-check every simulator**: Before concluding anything from a hand-written Python or C macro-simulator, cross-check it step-for-step against the raw Turing machine or Lean definition over concrete orbits/random seeds.
3. **No false proofs**: Never conflate empirical survival, histograms, or heuristic Borel–Cantelli hazard sums with mathematical density, probability, or non-halting proof.
4. **Log dead ends promptly**: Always record falsified conjectures and structural obstructions in `problems/<slug>/journal/failed_approaches.md` so other agents never waste compute repeating them.

---

## 6. Cleanliness, Compute Hygiene & Session Handoff

- **No stray artifacts in git**: Put compiled C/Rust binaries, large simulation checkpoints, and multi-MB JSON traces in `/tmp/` or `scratch/` (gitignored). Never commit `.pyc`, `__pycache__/`, `.lake/`, or temporary files.
- **Bound probe runtimes**: Any script executed by `problems/<slug>/verify.sh` must be deterministic and fast (a few seconds total). Long searches belong in standalone experiment scripts with explicit step/time limits.
- **Always leave a clean handoff**: Before finishing or pausing a session on a problem branch, update:
  1. `problems/<slug>/HANDOFF.md` (verified state, new theorems, dead ends, concrete next steps),
  2. `problems/<slug>/journal/` (`results.md`, `conjectures.md`, `failed_approaches.md`), and
  3. `PROBLEMS.md` (when claiming a new problem, resolving a machine, or merging to `main`).

See [`CONTRIBUTING.md`](./CONTRIBUTING.md) for full step-by-step instructions and examples.
