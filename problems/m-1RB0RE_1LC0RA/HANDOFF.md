# Handoff Guide — BB(6) Holdout Junk-Stack Bouncer (`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`)

> Follow repository-wide rules in [`../../AGENTS.md`](../../AGENTS.md) and [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md).

## 1. Current Status
- **Problem**: BB(6) Holdout Junk-Stack Bouncer (`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`), line 431 of the 515 list.
- **Lean Library**: `formal/M1RB0RE.lean` (`formal/M1RB0RE/`). Everything is about the mirrored machine `target`; `isNotHalt_holdout_of_mirror` transfers the result.
- **Last Verified State**: 2026-12-11, `verify_all.sh` passes with 17 audits. `Stack.lean` (stackL_step, stackR_step) compiles but is not yet registered.

## 2. Verified Facts & Architecture
- `hub x y l := (l <+ [0] <+ 1^y <+ [1,0]^x) {{A}}> default`. Junk `l` is nearest-first.
- `sweep`: `y+3 → y` with `x+5`. `reset0`: `y = 0`, any `l`. `y = 1`: `hub x 1 (l' <+ [0] <+ 1^j) = hub (x+1) j l'` is a tape identity (to be written).
- Junk levels: `(10)^m 1^j 0` (written `l <+ [0] <+ 1^j <+ [1,0]^m`), with `j ≠ 1`. An S level is one with `j = 2`, i.e. `l <+ [1,1,0] <+ [1,0]^m`.
- Key fact: `hub x 2 l` is itself an S level of block `x` on top of `l`. The `y = 2` reset is:
  - an outward pass over the S stack `x, m0, m1, …`: `chainL_B_01` plus `stackL_step`, where each block `b` becomes `[1,0,1,0,1,0,0] +> P^(b-2)` on the right;
  - a turnaround at the first non-S level X (this lemma reads X only and leaves the tail arbitrary);
  - a return pass that is a finite transducer with 4 carry types (`experiments/leangen/rclose.py`): post-pass block classes `{3, 4, ≥5}` and states C, D, B, each with at most 4 left cells;
  - an end lemma at the hub level, which ends with `[1,0,1,1] {{A}}> default`, giving `hub 1 (…)`.
- Junk family `H` (closed empirically): every S level other than the front has `m ≥ 5`. Deep S levels map to `(6, 2m−10)`, the last one to `(6, 2m−6)`, and X to `(m+7, j−3)`. Strip operations touch only the front.
- Invariant constraint: `3x + 5y ≥ 33`. It is preserved by sweep exactly, and it gives `x ≥ 8` at `y = 2`.
- Tools:
  - `experiments/leangen/gen431b.py`: generator with `LEFT`/`RIGHT` set to `"l"`/`"r"`/`"default"`, a WATCH hook, and right-symbolic failure detection;
  - `Norm.lean`: the `tape_norm` tactic;
  - `stk.py`, `rsteps.py`, `rclose.py`, `absy3.py`.

## 3. Failed Approaches (Do Not Repeat)
- Two-DFA CTL (SAT up to 11×11; 10×20 UNSAT), post* with DFAs of at most 7 states, Hennie crossing bounds over all W, the k-testable junk language, and the all-words hub family (FAIL-001 to FAIL-005, OBS-013). See `journal/failed_approaches.md`.
- The abstract closure with 2 or 3 explicit front levels fails only at S stacks. Do not enumerate stacks as cases; use induction (above).

## 4. Concrete Next Steps
1. Write `Stack.lean`: `stackL`/`lout` definitions and `leftPass` by induction, the `rchunks` reversal lemma, and right-pass carry lemmas generated from `rclose.py` with an induction over the chunk list.
2. Generate turnaround lemmas (X class × deepest class) and end lemmas (per carry type) with gen431b plus a WATCH at first arrival at the next separator.
3. Handle the front S level with `m0 ∈ {0, 1}`, which needs special left- and right-pass pieces.
4. Define the invariant `P` (hub, `3x+5y ≥ 33`, junk in `H` as a level list). Prove strip, y=1, y=0, sweep and y=2 closure, then `IsNotHalt.of_reachesPlus_invariant` and the initial reach from blank.
