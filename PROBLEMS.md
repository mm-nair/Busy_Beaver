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
| `holdout-116` | BB(6) Holdout `#116` | `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | BB(6) `FixedArityReduction` (`cryptids`) | `bb6/holdout-116` | `problems/holdout-116/` | `Holdout116` | `IN-PROGRESS` | Doubling-chain law, exact chain-end outcomes and infinite family of halting chain starts `C0(0, 2^(i+4) - 2i - 9)` in Lean (14 audited theorems). |
| `m-1RB1RF_1LC0RE` | BB(6) Odometer Stack-Digit Holdout | `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | BB(6) `OdometerReduction` (`cryptids`) | `bb6/m-1RB1RF_1LC0RE` | `problems/m-1RB1RF_1LC0RE/` *(on branch)* | `Odom1RB1RF` *(on branch)* | `IN-PROGRESS` | 2 audited Lean theorems (`highLevelNext_eq_nextDigits`, `arbitrarily_delayed_halt`); collision-jump simulator cross-checked; blank-tape gap-congruence conjecture falsified at interaction 124,075. |
| `holdout-183` | BB(6) Holdout `#183` | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | BB(6), mission-supplied `BB6_holdouts_515` index 183 | `bb6/holdout-183` | [Branch notes](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/HANDOFF.md) | `Holdout183` *(on branch)* | `IN-PROGRESS` | [OBSERVATION] Million-step raw/RLE probe and seven offline QAOA preflight gates pass; no live QPU submissions. Original machine unresolved; [preflight report](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/PREFLIGHT_REPORT.md). |
| `accel-deep-search` | BB(6) certified-acceleration deep search and FAR sibling transfer | Primary `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`; multiple targets | `cryptids` acceleration maps and FAR certificates | `bb6/accel-deep-search` | [Branch overview](https://github.com/mm-nair/Busy_Beaver/blob/bb6/accel-deep-search/problems/accel-deep-search/README.md) | `AccelDeepSearch` *(on branch)* | `IN-PROGRESS` | [OBSERVATION] Active multi-machine search and sibling-certificate transfer workstream; see branch journals for bounded results and verification status. |
| `holdout-358` | BB(6) Holdout `#358` | `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | BB(6) (`BB6_holdouts_515` index 358, halts on `F1`) | `bb6/holdout-358` | [Branch](https://github.com/mm-nair/Busy_Beaver/tree/bb6/holdout-358) | `Holdout358` *(on branch)* | `IN-PROGRESS` | [OBSERVATION] Active investigation; 9 `F`-visits in 200k steps collapsing to 1-parameter `(prefix ∈ {10, 110, 1000})(10)^n 11 [F:0] 0^inf`; Lean 4 resolution underway. |
| `m-1RB---_0LC0RB` | BB(6) Five Halt Windows (+ twin) | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` (+ twin `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`) | BB(6) `StackReduction` (`cryptids`; `BB6_holdouts_515` lines 387 & 380) | `bb6/m-1RB---_0LC0RB` | [Branch](https://github.com/mm-nair/Busy_Beaver/tree/bb6/m-1RB---_0LC0RB) | `M1RBHHH0LC0RB` *(planned)* | `IN-PROGRESS` | [UPSTREAM-VERIFIED] Claimed Tier 1 Class-S pair; both `HasStackReduction` modules pinned in `upstream/cryptids`; targeting two-epoch counter lemma + 17-token crossing bound. |
| `m-1RB1LE_1RC1LF` | BB(6) Overflow List Map (+ twin) | `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` (+ twin `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`) | BB(6) `StackReduction` (`cryptids`; `BB6_holdouts_515` lines 302 & 297) | `bb6/m-1RB1LE_1RC1LF` | [Branch](https://github.com/mm-nair/Busy_Beaver/tree/bb6/m-1RB1LE_1RC1LF) | `M1RB1LE1RC1LF` *(planned)* | `IN-PROGRESS` | [UPSTREAM-VERIFIED] Claimed Tier 1 Class-S pair; base-4 separator odometer `HasStackReduction` in `upstream/cryptids`; targeting integer list-map refill invariant (`run < 6`). |
| `m-1RB0LD_0LC0RE` | BB(6) Long-P2 Absorption Odometer | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | BB(6) `OdometerReduction` (`cryptids`; `BB6_holdouts_515` line 363) | `bb6/m-1RB0LD_0LC0RE` | [Branch](https://github.com/mm-nair/Busy_Beaver/tree/bb6/m-1RB0LD_0LC0RE) | `M1RB0LD0LC0RE` *(planned)* | `IN-PROGRESS` | [UPSTREAM-VERIFIED] Claimed Tier 1 Class-S odometer; `HasOdometerReduction` pinned in `upstream/cryptids`; targeting inductive left-counter margin invariant (`+3` absorption). |

---

## Naming Examples for Upcoming Problems (`UNCLAIMED`)

Agents claiming any of the targets below (or any other BB(6)/BB(7) machine) should create the corresponding branch off `main`, run `./scripts/new_problem.sh`, and move the row into **Active & Merged Problems**.

| Suggested Slug | Machine / Name | TM Standard Text | Suggested Branch | Suggested Lean Library | Status |
|---|---|---|---|---|---|
| `antihydra` | Antihydra (BB(6)) | `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | `bb6/antihydra` | `Antihydra` | `UNCLAIMED` |

> **Note**: Always verify exact TM standard text directly from `upstream/cryptids` or `bbchallenge` when initializing `problems/<slug>/journal/problem.md`.
