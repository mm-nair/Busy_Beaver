# Holdout #183 Pre-QPU `/goal` + Prompt (Codex <= 4,000 char safe)

Full detailed specification lives in `problems/holdout-183/PRE_QPU_SPEC.md`.

---

## 1. Short `/goal` Objective (paste this with `/goal` — under 1,700 chars)

```text
/goal Prepare BB(6) Holdout #183 (`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`) on branch `bb6/holdout-183` of `/home/chaeyun-kim/Busy_Beaver` to 100% readiness for an IBM Quantum Heron QAOA run — following `AGENTS.md`, `CONTRIBUTING.md`, and `problems/holdout-183/PRE_QPU_SPEC.md`.

HARD GUARDRAILS:
- NO `sorry` IN LEAN (nor `admit`, `sorryAx`, `native_decide`, `unsafe`, or custom `axiom`, even in comments).
- VERIFY ALL LEAN CAREFULLY (`./scripts/check_lean.sh`, `./scripts/verify_all.sh --problem holdout-183`, `#print axioms` subset of `{propext, Classical.choice, Quot.sound}`, `MIN_AXIOM_AUDITS` updated).
- DON'T EAT YOUR RAM: <= 8 GiB RSS per process, <= 10 GiB total (`max_parallel_shots=1, max_parallel_experiments=1, max_memory_mb=8192`; NEVER use `density_matrix` for `n > 12` qubits).
- ZERO LIVE IBM QPU SUBMISSIONS (100% local sim & `--dry-run` only).
- Stay strictly on branch `bb6/holdout-183` inside `problems/holdout-183/` & `formal/Holdout183/`; never touch `main` or `upstream/cryptids/`.

DONE WHEN ALL 7 GATES PASS:
1. Classical deep-dive (`>= 1M` steps + cross-checked macro/CTL check on `0 [A:1] 0 ... 1`) logged with epistemic tags.
2. Exact Ising/QUBO equivalence `< 1e-9` across 1,000 random bitstrings + global optimum.
3. Offline multi-start QAOA (`p=1,2`) frozen in `qaoa_183_frozen_config.json`.
4. Authentic IBM Heron heavy-hex transpilation (20 seeds) + noisy Heron sweep (`cz_err=0.0025, 0.005`) beats random baseline by `> 5 sigma` and hits exact optimum after 1-flip polish.
5. `run_ibm_183.py --dry-run --shots 2048` exits 0 with valid JSON + `--confirm-live` interlock.
6. `preflight_qpu_check.py` (all 7 gates, peak RSS `< 10 GiB`) + `./problems/holdout-183/verify.sh` exit 0.
7. `PREFLIGHT_REPORT.md`, `HANDOFF.md`, `README.md`, and `journal/*.md` updated and cleanly staged/committed on `bb6/holdout-183`.
```

---

## 2. Kick-Off Prompt (send right after setting `/goal`)

```text
Read `AGENTS.md`, `CONTRIBUTING.md`, `problems/holdout-183/HANDOFF.md`, and `problems/holdout-183/PRE_QPU_SPEC.md`, then execute Phases 1 through 6 on branch `bb6/holdout-183`.

Remember:
- NO `sorry` in Lean; verify all Lean carefully.
- Enforce the 10 GiB total / 8 GiB per-process RAM cap in every heavy script (`max_parallel_shots=1, max_parallel_experiments=1, max_memory_mb=8192`, never `density_matrix` for `n > 12`).
- Never submit a live IBM Quantum job — only prepare, verify locally, and pass `preflight_qpu_check.py` + `problems/holdout-183/verify.sh`.
- Produce `problems/holdout-183/PREFLIGHT_REPORT.md` with the exact estimated QPU seconds, optimal `p*`, shot budget, and one-line live launch command for my approval.
```
