# Busy Beaver Problems Registry

Central coordination ledger for all machines investigated in this repository. Before starting a new machine, check this table and `git branch -a` to avoid duplicate work.

Status legend:
- **`RESOLVED-HALT`** — Unconditional `[LEAN-MACHINE-THEOREM]` proving `IsHalt` kernel-verified in Lean 4.
- **`RESOLVED-NONHALT`** — Unconditional `[LEAN-MACHINE-THEOREM]` proving `IsDoesNotHalt` / `IsNotHalt` kernel-verified in Lean 4.
- **`IN-PROGRESS`** — Active investigation (merged partial formalization on `main` or active branch).
- **`OPEN`** — Verified partial formalization / obstructions merged on `main`; final resolution remains open (typically Collatz-hard).
- **`ARCHIVED`** — Preserved on an isolated branch only (non-blocking side-quest / dead-end infrastructure).
- **`UNCLAIMED`** — Suggested target following repository naming conventions (no active work yet).

---

## Consolidated & Active Problems

| Slug | Machine / Name | TM Standard Text | Family / Source | Branch | Directory | Lean Library | Status | Verified Summary |
|---|---|---|---|---|---|---|---|---|
| `m-1RB0RE_1LC0RA` | BB(6) Holdout `#431` (Junk-Stack Bouncer) | `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | BB(6) `BB6_holdouts_515` line 431 (DeepMind App. C) | `main` (active push) | [`problems/m-1RB0RE_1LC0RA/`](./problems/m-1RB0RE_1LC0RA/README.md) | [`M1RB0RE`](./formal/M1RB0RE.lean) | `IN-PROGRESS` | **PRIMARY NON-HALT TARGET.** 13 Lean modules, **28 audited theorems** (`Mirror`, `Hub`, `Sweep`, `Reset0`, `Scan`, `Norm`, `Y2A`, `Stack`, `StackR`, `StackRun`, `Turn`, `Turn2`, `End`). Pure combinatorial closure candidate (no Collatz number theory required); closing `y=2` stack/level invariant. |
| `holdout-623` | BB(6) Holdout `#623` (+ `#568`, `#746`, `#644`) | `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | BB(6) `FixedArityReduction` (`cryptids`) | `main` | [`problems/holdout-623/`](./problems/holdout-623/README.md) | [`Holdout623`](./formal/Holdout623.lean) | `OPEN` | 20 Lean modules, **189 audited theorems** (Phase 8C complete); parity shield, Era-Return map, Böttcher/telescoping, Two-DFA CTL & AffRLE/cone impossibility, `#568` bisimulation, `#746`/`#644` exact targets. |
| `holdout-116` | BB(6) Holdout `#116` | `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | BB(6) `cryptids` acceleration | `main` | [`problems/holdout-116/`](./problems/holdout-116/README.md) | [`Holdout116`](./formal/Holdout116.lean) | `OPEN` | 5 Lean modules, **35 audited theorems** (`Chain`, `SecondStack`, `HaltSet`, `Micro`, `Parity`); proves `isHalt_iff_odd_chain_start` (exact reduction to `C0(0, 1)` or `C0(0, 2^(i+4) - 2i - 9)`). |
| `accel-deep-search` | BB(6) certified-acceleration deep search & SOBC era tower | Primary `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` + 515 holdouts scan | `cryptids` accelerations & SOBC | `main` | [`problems/accel-deep-search/`](./problems/accel-deep-search/README.md) | [`AccelDeepSearch`](./formal/AccelDeepSearch.lean) | `OPEN` | 17 Lean modules, **47 audited theorems**: exact funnel/exposure halting criteria for S2 (`#391`) & S4 (`#660`), and Lean proof SOBC survives eras 1–2 (no halt within `10^(2.9×10^23)` steps); includes `BB6_holdouts_515.txt` & accelerated C/C++ simulators. |
| `m-1RB1RF_1LC0RE` | BB(6) Odometer Stack-Digit Holdout | `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | BB(6) `OdometerReduction` (`cryptids`) | `main` | [`problems/m-1RB1RF_1LC0RE/`](./problems/m-1RB1RF_1LC0RE/README.md) | [`Odom1RB1RF`](./formal/Odom1RB1RF.lean) | `OPEN` | 1 Lean module, **2 audited theorems** (`highLevelNext_eq_nextDigits`, `arbitrarily_delayed_halt`); collision-jump simulator cross-checked; blank-tape gap-congruence conjecture falsified at interaction 124,075. |
| `holdout-183` | BB(6) Holdout `#183` | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | BB(6), `BB6_holdouts_515` index 183 | `origin/bb6/holdout-183` *(archived)* | [Branch notes](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/HANDOFF.md) | `Holdout183` *(on branch)* | `ARCHIVED` | Offline IBM QAOA preflight study only (`Holdout183.lib_ready : True`); no live QPU runs, original machine unresolved. Preserved on branch to avoid polluting `main`. |

---

## Unclaimed Targets (`UNCLAIMED`)

*(Note: Previously empty placeholder branches `bb6/holdout-358`, `bb6/m-1RB---_0LC0RB`, `bb6/m-1RB1LE_1RC1LF`, and `bb6/m-1RB0LD_0LC0RE` had zero commits beyond `main` and are listed here as unclaimed candidates.)*

| Suggested Slug | Machine / Name | TM Standard Text | Suggested Branch | Suggested Lean Library | Notes | Status |
|---|---|---|---|---|---|---|
| `holdout-358` | BB(6) Holdout `#358` | `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | `bb6/holdout-358` | `Holdout358` | `BB6_holdouts_515` line 358 (halts on `F1`) | `UNCLAIMED` |
| `m-1RB---_0LC0RB` | BB(6) Five Halt Windows (+ twin) | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | `bb6/m-1RB---_0LC0RB` | `M1RBHHH0LC0RB` | `StackReduction` in `upstream/cryptids` (`BB6_holdouts_515` lines 387 & 380) | `UNCLAIMED` |
| `m-1RB1LE_1RC1LF` | BB(6) Overflow List Map (+ twin) | `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | `bb6/m-1RB1LE_1RC1LF` | `M1RB1LE1RC1LF` | `StackReduction` in `upstream/cryptids` (`BB6_holdouts_515` lines 302 & 297) | `UNCLAIMED` |
| `m-1RB0LD_0LC0RE` | BB(6) Long-P2 Absorption Odometer | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | `bb6/m-1RB0LD_0LC0RE` | `M1RB0LD0LC0RE` | `OdometerReduction` in `upstream/cryptids` (`BB6_holdouts_515` line 363) | `UNCLAIMED` |
| `antihydra` | Antihydra (BB(6)) | `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | `bb6/antihydra` | `Antihydra` | Classic BB(6) Collatz-like cryptid | `UNCLAIMED` |

> **Note**: Always verify exact TM standard text directly from `upstream/cryptids` or `bbchallenge` when initializing `problems/<slug>/journal/problem.md`.
