# Claude Code Instructions (`Busy_Beaver`)

Read and follow [`AGENTS.md`](./AGENTS.md), [`CONTRIBUTING.md`](./CONTRIBUTING.md), and [`PROBLEMS.md`](./PROBLEMS.md) before making any changes.

Critical non-negotiables:
- Never commit problem work directly to `main`; use a canonical branch: `bb<n>/m-<RowA>_<RowB>` (extend to 3 rows if 2 rows collide), `bb<n>/<cryptid>`, `search/<slug>`, `shared/<slug>`, or `infra/<slug>`. Do not create new `holdout-<id>` branches, never push empty placeholder branches, and never push tool-prefixed branches (`t3/*`, `codex/*`, `claude/*`) to `origin`.
- Delete branches (local and `origin`) once merged into `main`.
- In a linked git worktree, run `./scripts/setup_worktree.sh` first to share the precompiled `upstream/cryptids/.lake` cache.
- Keep all work isolated in `problems/<slug>/`, `hpc/jobs/<snake_slug>/`, and `formal/<LeanLib>.lean` + `formal/<LeanLib>/`.
- Never modify `upstream/cryptids/`.
- Zero `sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, or custom `axiom` anywhere in `formal/` (not even in comments).
- Verify with `./scripts/verify_all.sh --problem <slug>` before committing milestones or opening a PR.
