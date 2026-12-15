# Handoff Guide — BB(6) Holdout #10 (`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`)

> Follow repository-wide rules in [`../../AGENTS.md`](../../AGENTS.md) and [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md).

## 1. Current Status
- **Problem**: BB(6) Holdout #10 (`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`)
- **Lean Library**: `formal/M1RB1LF1LC1RD.lean` (`formal/M1RB1LF1LC1RD/MacroRules.lean`)
- **Last Verified State** (2026-12-14): `./scripts/verify_all.sh --problem m-1RB1LF_1LC1RD` passes; 6 audited theorems, leanchecker OK, probe OK.

## 2. Verified Facts & Architecture
- `M1RB1LF1LC1RD.absorb_reachesPlus` `[LEAN-LEMMA]`: `tl (011)^2 1^(3t+2) 00 [C0] 0^6 tr ⊢⁺ tl 1^(3t+11) 00 [C0] 0^3 tr`.
- `M1RB1LF1LC1RD.merge_reachesPlus` `[LEAN-LEMMA]`: `tl 0 (011) 1^(3t+2) 00 [C0] 0^6 tr ⊢⁺ tl 1^(3t+9) 00 [C0] 0^3 tr`.
- The Python Cert mirror (`experiments/cert/`) reproduces upstream `Cert` semantics exactly: generated scripts check by `decide`/`rfl` in about 5 s.
- Macro picture (`journal/results.md` `OBS-002`/`OBS-003`): R-configs `P 2^m X`, accumulator `X ≡ 2 (mod 3)`, left sweep phases follow a mod-3 automaton, prefixes form a nested token stack.

## 3. Failed Approaches (Do Not Repeat)
- Finite hub families: impossible, prefixes nest (`FAIL-001`).
- Two-DFA CTL with ≤ 10 states per side from step 2000 or ≤ 8 from blank: UNSAT (`OBS-006`).
- Hand-designed DFA families: all leak (`FAIL-005`).

## 4. Concrete Next Steps
1. **CTL via SAT at larger sizes.** Run `experiments/sat/ctlsat3.py <TM> n n 2000 <solver>` for n = 11…16 (each run is single-threaded; n = 10 took about 15 min). If SAT, feed the printed `dL`/`dR` into `experiments/cert/gen_ctl_lean.py` to get a full Lean proof. For acceptance sets of thousands of tuples, `decide +kernel` over list membership may be slow; write a checker with an indexed `Bool` table if needed.
2. **Stack proof.** Prove per-run sweep rules with Cert (dflt = false, arbitrary tails), one per (phase, run residue, separator type), then do Lean induction over the run list for the left sweep, the C-turn absorber, and the L-turn pass. The absorb and merge rules are the first such rules.
3. **#72** follows from the same work mirrored.
