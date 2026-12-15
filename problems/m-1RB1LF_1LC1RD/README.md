# BB(6) Holdout #10 (`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`)

> **Status**: `IN-PROGRESS` — strong structural non-halting evidence (no halting branch found in any macro case); two Lean macro lemmas verified; full proof open.
> **Lean Library**: [`formal/M1RB1LF1LC1RD.lean`](../../formal/M1RB1LF1LC1RD.lean) (`formal/M1RB1LF1LC1RD/`)

## 1. Machine & Upstream Provenance
- **Turing Machine**: `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` (halts only on `E1`).
- **Upstream Reduction**: none; the machine is absent from `upstream/cryptids/`.
- **Twin**: #72 `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` has the mirrored macro dynamics.

## 2. Key Results Established Here
- `[LEAN-LEMMA]` `M1RB1LF1LC1RD.absorb_reachesPlus`: generic absorb macro rule `… 2 2 X → … (X+9)` for all `X ≡ 2 (mod 3)` and arbitrary tails, via upstream `BusyBeaver.Cert`.
- `[LEAN-LEMMA]` `M1RB1LF1LC1RD.merge_reachesPlus`: generic merge macro rule `… a 2 X → … (a+X+7)`.
- `[OBSERVATION]` Macro structure `P 2^m X` (prefix stack, 2-block, accumulator `X ≡ 2 mod 3`); the 3/2 Collatz-like map on `X` never matters for halting because every parity branch continues.
- `[OBSERVATION]` No halt from any tested macro configuration, random natural tape, or random tape with zero-gaps ≤ 2.
- `[FALSIFIED]` The four observed hub families are not closed (prefixes nest), so a finite Cert hub proof is impossible; small two-DFA CTL certificates do not exist (≤ 10 states per side from step 2000).

See `journal/results.md` for exact statements and `journal/failed_approaches.md` for dead ends.

## 3. Verification
```bash
./scripts/verify_all.sh --problem m-1RB1LF_1LC1RD
```

## 4. Tooling (`experiments/`)
- `cert/certpy.py`, `cert/drive.py`: Python mirror of upstream `BusyBeaver.Cert` (symbolic tapes, steps, shifts, rewrites, rules, iteration) that emits Lean instruction lists.
- `cert/gen_absorb.py`, `cert/merge_rule.py`: generate the Lean data in `formal/M1RB1LF1LC1RD/MacroRules.lean`.
- `cert/gen_ctl_lean.py`: turns any two-DFA CTL certificate valid from step `N0` into a complete Lean `IsNotHalt` proof (Cert `checkInit` for the prefix, `CtlCert.ctlInv_step` closure, `IsNotHalt.of_reachesPlus_invariant`). Tested end to end on a known machine.
- `sat/ctlsat3.py`: two-DFA CTL SAT encoding with BFS symmetry breaking and an optional late start configuration; `sat/ctlfix.py`: hybrid search with one side fixed.
- `explore.py`, `phases.py`, `hubcheck.py`, `shapebfs.py`, `h10.c`, `rnd3.c`, `rnd4.c`, `runs2.c`, `recdump.c`, `shapes2.py`: simulators and macro probes.
- `check_absorb.py`: fast probe run by `verify.sh`.

See [`HANDOFF.md`](./HANDOFF.md) for next steps.
