# Handoff Guide — BB(6) Holdout Junk-Stack Bouncer (`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`)

> Follow repository-wide rules in [`../../AGENTS.md`](../../AGENTS.md) and [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md).

## 1. Current Status
- **Problem**: BB(6) Holdout Junk-Stack Bouncer (`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`), line 431 of the 515 list.
- **Lean Library**: `formal/M1RB0RE.lean` (`formal/M1RB0RE/`). Everything is about the mirrored machine `target`; `isNotHalt_holdout_of_mirror` transfers the result.
- **Last Verified State**: 2026-12-11, commit f5efaa9, `verify_all.sh` passes with 23 audits.
  - `Stack.lean`: `stackL`, `lout`, `leftPass` (induction), `rchunks`, `lout_eq`.
  - `StackR.lean`: 9 generated return-pass steps.
  - `StackRun.lean`: `Carry` (cg, cd, cb), `rstep` (dispatcher for blocks ≥ 3), `rightPass` (induction), `routAll`, `finalC`.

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
Pipeline for `y = 2` with the S stack. Write `hub (x'+2) 2 (stackL ms Xp) = stackL (x'::ms) Xp {{A}}> default`, then:
- one step to `stackL (x'::ms) Xp <{{B}} ([1] +> default)`;
- `leftPass`, giving `Xp <{{B}} rchunks (reverse (x'::ms)) ([1] +> default)`;
- turnaround (to generate): `Xp <{{B}} ([sep] +> P^nd +> T) ⊢⁺ (Xp' <+ ctx c) {{c.st}}> T`;
- `rightPass` over the remaining chunks, ending with the x chunk (generic, carry cg);
- end lemma (to generate): `L {{C}}> ([1] +> default)`, giving `... <+ [1,0,1,1] {{A}}> default`, i.e. `hub 1 (2x-11) J'`.
Open design problem: re-parse the `routAll` output into a level list, `enc lv = foldr (enc rest <+ [0] <+ 1^j <+ P^m)`. Level boundaries sit inside the `routL` pieces: a piece is `1^a ++ [0] ++ P^6 ++ 1^3`-like, and its trailing ones merge with the next piece. Define an output-level function with one-piece lookahead and prove `routAll = enc` by induction.
Front S levels with `m ∈ {0,…,4}`: block `m+2` needs `m ≥ 0` in `stackL`, so `m_orig ≥ 2`. Chunk classes `n ∈ {0,1,2}` need extra `rstep` variants. `m_orig ∈ {0,1}` needs a separate encoding.

1. Write `Stack.lean`: `stackL`/`lout` definitions and `leftPass` by induction, the `rchunks` reversal lemma, and right-pass carry lemmas generated from `rclose.py` with an induction over the chunk list.
2. Generate turnaround lemmas (X class × deepest class) and end lemmas (per carry type) with gen431b plus a WATCH at first arrival at the next separator.
3. Handle the front S level with `m0 ∈ {0, 1}`, which needs special left- and right-pass pieces.
4. Define the invariant `P` (hub, `3x+5y ≥ 33`, junk in `H` as a level list). Prove strip, y=1, y=0, sweep and y=2 closure, then `IsNotHalt.of_reachesPlus_invariant` and the initial reach from blank.

## 5. Findings since commit 6717bd0 (scripts in `experiments/leangen/`)
- `End.lean` (`end_raw`, not yet registered): `(l {{C}}> ([1] +> default)) ⊢⁺ ((l <+ [1,0,1,1]) {{A}}> default)`.
- Head of the pass (hub level plus front S level `(m0,2)`, stopping in state B on entry to the stack below; `STOPLEFT` hook in gen431b): the right side becomes `[sep] ++ w(m0) ++ P^(x-2) +> [1] +> default`, where `w(m0) = P^(m0-2) ++ [sep]` for `m0 ≥ 2`, `w(1) = [1,0,1,0,0]` and `w(0) = [1,0,0]`.
- Better turnaround (15 X classes, `mX ∈ {0,1,≥2}`, `jX ∈ {0,3,4,5,≥6}`): stop at first arrival at the deepest chunk's separator. The carry is then either C (= cg) or A with ctx `[1,1,0]` (new carry `ca`). `rstep` from ca: n ≥ 3 gives cg, n = 2 gives cb, n = 1 gives cd, n = 0 gives E (new).
- Piece structure: `routL c n = N(n) ++ F(c)`, where:
  - `N(3) = [1,0]^3`, `N(4) = [1,0]^4`, `N(k+5) = [1,1]^k ++ [1,0]^7`;
  - `F(cg) = [1,1,1]`, `F(cd) = [0,1,0,1,0,1,0]`, `F(cb) = [1,1,0,1,0,1,0]`.
- The carry comes from the previous chunk, so pieces regroup into levels `(10)^6 1^a(n) 0` with `a(3) = 0`, `a(4) = 2`, `a(n) = 2n−6`. Deep S outputs therefore only come from `n = 4`, as `(6,2)`, which keeps the family where deep S levels have `m ≥ 5` closed.
- Final phase (front plus x chunk plus end, `fgen.py`) works with a one-chunk context except when a front with `m0 ∈ {1,4}` follows an n=4 chunk. Then the machine makes one extra back-and-forth sweep over the maximal run of n=4 pieces, about 140 steps per level, linear in the run length (`junksys` probe). That sweep needs its own induction lemma over the n=4 run.

## 6. Complete y=2 case table (design as of commit e37f444)
1. **Head.**
   - Front non-S: X is the front itself and the deepest chunk is the x chunk.
   - Front S with `m0 ≥ 2`: lies inside `stackL`, chunk `n0 = m0 − 2`.
   - Front S with `m0 ∈ {0,1}`: 2 special head lemmas, `R_front = [sep] ++ w(m0) ++ P^(x-2) +> [1] +> default`.
2. **`leftPass`** over the deep chunks (done).
3. **Turnaround.** 15 X classes, stopping at the deepest separator; carry is cg, or ca with ctx `[1,1,0]` (`fgen`/`tgen`-style generation).
4. **`rightPass`** over deep chunks (n ≥ 3), with `rstep` extended by `ca` (3 lemmas, all ending in cg).
5. **Final phase.**
   - Front `m0 ≥ 5` or non-S front: `rstep` and `end_raw` only.
   - Front `m0 ∈ {0..4}`: `Final(c, m0)` direct for 17 of the 20 `(c, m0)` pairs (`final2.py`). The exceptions:
     - `(cb, 1)` and `(cb, 4)`: back-sweep. Write the trailing run of n=4 pieces as the block `U^u` with `U = [1,0]^4 ++ [1,1,0,1,0,1,0]` (= `routL cb 4`); B chains over U both ways, so the lemma is straight-line for each `c' ∈ {cg, cd}` (carry into the first chunk of the run) and `u ∈ {0, 1, ≥2}`.
     - `(ca, 2)`: front directly after X; needs X-specific context (15 lemmas).
6. **Re-parse of the output into levels.** Use the regrouping `routL c n = N(n) ++ F(c)`, giving levels `(6, a(n))`, plus per-case equalities for turnaround outputs. Then `Good(new junk)`.

## 7. Final-phase status (commit after aafd981)
- gen431b now supports a left carry (`CARRYL[0] = True`; event `carryL`; `chain_lemma(name, "carryL", st, word, c, o)`). It is not yet needed by any leaf.
- `fexplore.py`: context-refinement explorer for `Final(c, m0)`, `m0 ∈ 0..4`. It adds previous right-pass pieces as context when the head reaches them, and splits symbolic offsets.
  - Result: 33 leaves OK. The open cases are `cb` with `m0 ∈ {1,4}` (runs of n=4 pieces: use the `U^u` block, which chains) and the turnaround-context variants (`ca`, `m0=2`, and runs whose first piece follows the turnaround directly).
- A generic previous piece needs `k ≥ 2` symbolic (`[1,1]^(k+2)`) or `k = 1` literal. The case `k = 0` reaches one piece further.
- Lean dispatch plan: write `routAll` on `ns' ++ tail` (an append lemma) and split on the classes of the last 1–3 chunks (and the n=4 run decomposition `ns' ++ n1 :: replicate r 4`).
