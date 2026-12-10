# Claude Code Instructions (`Busy_Beaver`)

Read and follow [`AGENTS.md`](./AGENTS.md), [`CONTRIBUTING.md`](./CONTRIBUTING.md), and [`PROBLEMS.md`](./PROBLEMS.md) before making any changes.

Critical non-negotiables:
- Never commit problem work directly to `main`; work on a dedicated problem branch (`bb6/holdout-<id>`, `bb6/m-<tm-prefix>`, `bb6/<cryptid>`, `bb<n>/<slug>`, or `infra/<slug>`).
- In a linked git worktree, run `./scripts/setup_worktree.sh` first to share the precompiled `upstream/cryptids/.lake` cache.
- Keep all work isolated in `problems/<slug>/` and `formal/<LeanLib>.lean` + `formal/<LeanLib>/`.
- Never modify `upstream/cryptids/`.
- Zero `sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, or custom `axiom` anywhere in `formal/` (not even in comments).
- Verify with `./scripts/verify_all.sh --problem <slug>` before committing milestones or opening a PR.
