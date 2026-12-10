# Busy Beaver Problems Registry

Central coordination ledger for all machines investigated in this repository. Before starting a new machine, check this table and `git branch -a` to avoid duplicate work.

Status legend:
- **`RESOLVED-HALT`** — Unconditional `[LEAN-MACHINE-THEOREM]` proving `IsHalt` kernel-verified in Lean 4.
- **`RESOLVED-NONHALT`** — Unconditional `[LEAN-MACHINE-THEOREM]` proving `IsDoesNotHalt` / `IsNotHalt` kernel-verified in Lean 4.
- **`IN-PROGRESS`** — Active investigation on a dedicated branch.
- **`OPEN`** — Verified partial formalization / obstructions merged on `main`; final resolution remains open.
- **`UNCLAIMED`** — Suggested target following repository naming conventions (no active work yet).

---

## Active & Merged Problems

| Slug | Machine / Name | TM Standard Text | Family / Source | Branch | Directory | Lean Library | Status | Verified Summary |
|---|---|---|---|---|---|---|---|---|
| `holdout-623` | BB(6) Holdout `#623` (+ `#568`, `#746`, `#644`) | `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | BB(6) `FixedArityReduction` (`cryptids`) | `main` (continue on `bb6/holdout-623`) | [`problems/holdout-623/`](./problems/holdout-623/README.md) | [`Holdout623`](./formal/Holdout623.lean) | `OPEN` | 20 Lean modules, **189 audited theorems** (Phase 8C complete); parity shield, Era-Return map, Böttcher/telescoping, Two-DFA CTL & AffRLE/cone impossibility, `#568` bisimulation, `#746`/`#644` exact targets. |
| `m-1RB1RF_1LC0RE` | BB(6) Odometer Stack-Digit Holdout | `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | BB(6) `OdometerReduction` (`cryptids`) | `bb6/m-1RB1RF_1LC0RE` | `problems/m-1RB1RF_1LC0RE/` *(on branch)* | `Odom1RB1RF` *(on branch)* | `IN-PROGRESS` | 2 audited Lean theorems (`highLevelNext_eq_nextDigits`, `arbitrarily_delayed_halt`); collision-jump simulator cross-checked; blank-tape gap-congruence conjecture falsified at interaction 124,075. |
| `holdout-183` | BB(6) Holdout `#183` | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | BB(6), mission-supplied `BB6_holdouts_515` index 183 | `bb6/holdout-183` | [Branch notes](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/HANDOFF.md) | `Holdout183` *(on branch)* | `IN-PROGRESS` | [OBSERVATION] Million-step raw/RLE probe and seven offline QAOA preflight gates pass; no live QPU submissions. Original machine unresolved; [preflight report](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/PREFLIGHT_REPORT.md). |
| `accel-deep-search` | BB(6) certified-acceleration deep search and FAR sibling transfer | Primary `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`; multiple targets | `cryptids` acceleration maps and FAR certificates | `bb6/accel-deep-search` | [Branch overview](https://github.com/mm-nair/Busy_Beaver/blob/bb6/accel-deep-search/problems/accel-deep-search/README.md) | `AccelDeepSearch` *(on branch)* | `IN-PROGRESS` | [OBSERVATION] Active multi-machine search and sibling-certificate transfer workstream; see branch journals for bounded results and verification status. |

---

## Naming Examples for Upcoming Problems (`UNCLAIMED`)

Agents claiming any of the targets below (or any other BB(6)/BB(7) machine) should create the corresponding branch off `main`, run `./scripts/new_problem.sh`, and move the row into **Active & Merged Problems**.

| Suggested Slug | Machine / Name | TM Standard Text | Suggested Branch | Suggested Lean Library | Status |
|---|---|---|---|---|---|
| `antihydra` | Antihydra (BB(6)) | `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | `bb6/antihydra` | `Antihydra` | `UNCLAIMED` |

> **Note**: Always verify exact TM standard text directly from `upstream/cryptids` or `bbchallenge` when initializing `problems/<slug>/journal/problem.md`.
