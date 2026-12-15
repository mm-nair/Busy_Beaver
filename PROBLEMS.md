# Busy Beaver Problems Registry

Central coordination ledger for all machines and multi-machine searches in this repository. Before starting new work, check this ledger and `git branch -a` to avoid duplicate effort.

> **Naming convention (effective 2026-12-14)**:
> - Single machine (or twin pair): branch `bb<n>/m-<prefix>`, directory `problems/m-<prefix>/`, Lean library `M<Prefix>` (`---` $\to$ `HHH`, no `_`). Use 2 rows (`RowA_RowB`), or 3 rows (`RowA_RowB_RowC`) if 2 rows collide with an unrelated machine. Famous named cryptids may use `bb<n>/<name>`. Do **not** create new `holdout-<id>` branches/slugs — record numeric list IDs in the **Aliases** column below.
> - Multi-machine sweeps / surveys / deciders: branch `search/<slug>`, directory `problems/search-<slug>/` and/or `hpc/jobs/<snake_slug>/`.
> - Legacy merged entries (`holdout-623`, `holdout-116`, `accel-deep-search`, `m-1RB1RF_1LC0RE` / `Odom1RB1RF`, `m-1RB0RE_1LC0RA` / `M1RB0RE`, and archived branch `origin/bb6/holdout-183`) are grandfathered.

Status legend:
- **`RESOLVED-HALT`** — Unconditional `[LEAN-MACHINE-THEOREM]` proving `IsHalt` kernel-verified in Lean 4.
- **`RESOLVED-NONHALT`** — Unconditional `[LEAN-MACHINE-THEOREM]` proving `IsDoesNotHalt` / `IsNotHalt` kernel-verified in Lean 4.
- **`IN-PROGRESS`** — Active investigation (merged partial formalization on `main` or active branch).
- **`OPEN`** — Verified partial formalization / obstructions merged on `main`; final resolution remains open (typically Collatz-hard).
- **`ARCHIVED`** — Preserved on an isolated branch only (non-blocking side-quest / dead-end infrastructure).
- **`UNCLAIMED`** — Suggested target following repository naming conventions (no active work yet).

---

## Single-Machine Investigations

| Slug | Aliases / Name | TM Standard Text | Family / Source | Branch | Directory | Lean Library | Status | Verified Summary |
|---|---|---|---|---|---|---|---|---|
| `m-1RB0RE_1LC0RA` | `BB6_holdouts_515` `#431` (Junk-Stack Bouncer) | `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | DeepMind App. C | `main` | [`problems/m-1RB0RE_1LC0RA/`](./problems/m-1RB0RE_1LC0RA/README.md) | [`M1RB0RE`](./formal/M1RB0RE.lean) | `IN-PROGRESS` | **PRIMARY NON-HALT TARGET.** 13 Lean modules, **28 audited theorems** (`Mirror`, `Hub`, `Sweep`, `Reset0`, `Scan`, `Norm`, `Y2A`, `Stack`, `StackR`, `StackRun`, `Turn`, `Turn2`, `End`). Pure combinatorial closure candidate (no Collatz number theory required); closing `y=2` stack/level invariant. |
| `m-1RB1LF_1LC1RD` | `BB6_holdouts_515` `#10` (+ mirror twin `#72`) | `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | BB(6) nested-token macro stack | `main` | [`problems/m-1RB1LF_1LC1RD/`](./problems/m-1RB1LF_1LC1RD/README.md) | [`M1RB1LF1LC1RD`](./formal/M1RB1LF1LC1RD.lean) | `IN-PROGRESS` | 1 Lean module (`MacroRules`), **6 audited theorems** via upstream `BusyBeaver.Cert` (`absorb_reachesPlus`, `merge_reachesPlus`, etc.) + Python `Cert` mirror & Lean generator + SAT CTL scripts (`<= 10` states UNSAT). |
| `holdout-623` *(legacy)* | `cryptids` `#623` (+ `#568`, `#746`, `#644`) | `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | `FixedArityReduction` (`cryptids`) | `main` | [`problems/holdout-623/`](./problems/holdout-623/README.md) | [`Holdout623`](./formal/Holdout623.lean) | `OPEN` | 20 Lean modules, **189 audited theorems** (Phase 8C complete); parity shield, Era-Return map, Böttcher/telescoping, Two-DFA CTL & AffRLE/cone impossibility, `#568` bisimulation, `#746`/`#644` exact targets. |
| `holdout-116` *(legacy)* | `cryptids` `#116` | `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | `cryptids` acceleration | `main` | [`problems/holdout-116/`](./problems/holdout-116/README.md) | [`Holdout116`](./formal/Holdout116.lean) | `OPEN` | 5 Lean modules, **35 audited theorems** (`Chain`, `SecondStack`, `HaltSet`, `Micro`, `Parity`); proves `isHalt_iff_odd_chain_start` (exact reduction to `C0(0, 1)` or `C0(0, 2^(i+4) - 2i - 9)`). |
| `m-1RB1RF_1LC0RE` | Odometer Stack-Digit Holdout | `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | `OdometerReduction` (`cryptids`) | `main` | [`problems/m-1RB1RF_1LC0RE/`](./problems/m-1RB1RF_1LC0RE/README.md) | [`Odom1RB1RF`](./formal/Odom1RB1RF.lean) | `OPEN` | 1 Lean module, **2 audited theorems** (`highLevelNext_eq_nextDigits`, `arbitrarily_delayed_halt`); collision-jump simulator cross-checked; blank-tape gap-congruence conjecture falsified at interaction 124,075. |
| `m-1RB0LB_1RC0LA_1LB0RD` | `BB6_holdouts_515` `#318` (line `315`) + start-state twin `#140` (line `139`) | `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | BB(6) recursive stack cryptid | `main` | [`problems/m-1RB0LB_1RC0LA_1LB0RD/`](./problems/m-1RB0LB_1RC0LA_1LB0RD/README.md) | — *(research only)* | `OPEN` | Raw-TM-verified base-3 affine stack laws, Period-44 depth-3 pump (`[296,129,c] -> [296,129,c+21912]`), unbounded pump promotion (`m = 3 -> 5 -> 7 -> ... -> 136+`), and live raw-TM halting (`[30,2,1,15] <B`) & wall-breaking (`[30,7,3,15] <B`) hazards on simultaneous adjacent drain. |
| `holdout-183` *(legacy)* | `BB6_holdouts_515` `#183` | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | BB(6) holdout | `origin/bb6/holdout-183` *(archived)* | [Branch notes](https://github.com/mm-nair/Busy_Beaver/blob/bb6/holdout-183/problems/holdout-183/HANDOFF.md) | `Holdout183` *(on branch)* | `ARCHIVED` | Offline IBM QAOA preflight study only (`Holdout183.lib_ready : True`); no live QPU runs, original machine unresolved. Preserved on branch to avoid polluting `main`. |

---

## Multi-Machine Sweeps, Surveys & Decider Campaigns

| Slug | Scope | Branch | Directory | Lean Library | Status | Verified Summary |
|---|---|---|---|---|---|---|
| `accel-deep-search` *(legacy)* | BB(6) certified-acceleration deep search & SOBC era tower (`BB6_holdouts_515`) | `main` | [`problems/accel-deep-search/`](./problems/accel-deep-search/README.md) | [`AccelDeepSearch`](./formal/AccelDeepSearch.lean) | `OPEN` | 17 Lean modules, **47 audited theorems**: exact funnel/exposure halting criteria for S2 (`#391`) & S4 (`#660`), and Lean proof SOBC survives eras 1–2 (no halt within `10^(2.9×10^23)` steps); includes `BB6_holdouts_515.txt` & accelerated C/C++ simulators. |
| `search-bb6-survey-151-510` | Structural survey of 359 BB(6) holdouts (indices 151–510) + iterated lexicographic counter `#167` | `main` | [`problems/search-bb6-survey-151-510/`](./problems/search-bb6-survey-151-510/README.md) | — *(research only)* | `OPEN` | Screened 359 machines (`survey_screen.tsv`); 2–6 state FAR SAT UNSAT for all 359; identified `#167` (`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` + twin `#344`) as an iterated lexicographic counter (`Inc^(2^j)` rounds, 7,949-state epoch 0, overflow 1 at `4.07×10^6`, overflow 2 near `2^33`). |
| `bb6_mega_decider` | Turnkey UW Hyak Klone Slurm suite (bit-DFA PDS, CTL, BBR, CPS, RLE) across `BB6_unsolved_511.txt` | `main` | [`hpc/jobs/bb6_mega_decider/`](./hpc/jobs/bb6_mega_decider/PROXY_INSTRUCTIONS.md) | — *(HPC C++/Slurm)* | `OPEN` | Multi-engine C++20 decider package + `BB6_unsolved_511.txt` and turnkey `stf` Slurm job scripts. |
| `bb6_macro_rle_decider` | Variable-length macro/RLE & affine-return C++ decider benchmark across all 510 eligible holdouts | `main` | [`hpc/jobs/bb6_macro_rle_decider/`](./hpc/jobs/bb6_macro_rle_decider/README.md) | — *(HPC C++/Python)* | `OPEN` | Raw-interpreter cross-checked C++ macro/RLE engine + independent Python certificate checker (10/10 controls pass; 0 holdout verdicts); reached `1.72×10^14` exact bit steps on `#269` (`bbchallenge #424`) in 50M macro events. |
| `bb6_sat_far_ctl` | 192-core Hyak parallel Kissat SAT-FAR (`m=7..14`) & Two-DFA SAT-CTL (`9×9..14×14`) sweep | `main` | [`hpc/jobs/bb6_sat_far_ctl/`](./hpc/jobs/bb6_sat_far_ctl/PROXY_INSTRUCTIONS.md) | — *(HPC Python/Kissat)* | `OPEN` | Targets `#10`, `#431`, `#167`, and all 22 log-growth holdouts with no upstream reduction; independently re-verifies every SAT model and exports Lean-ready JSON certificates. |

---

## Unclaimed Targets (`UNCLAIMED`)

*(Never create empty remote branches for unclaimed machines — claim a target here only when opening a real work branch.)*

| Canonical Slug | Aliases / Name | TM Standard Text | Canonical Branch | Canonical Lean Library | Notes | Status |
|---|---|---|---|---|---|---|
| `m-1RB1LA_1LC1RD` | `BB6_holdouts_515` `#167` (+ twin `#344`, `#444`, `#477`) | `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` | `bb6/m-1RB1LA_1LC1RD` | `M1RB1LA1LC1RD` | Top candidate from `search-bb6-survey-151-510`: iterated lexicographic counter (`Inc^(2^j)`) | `UNCLAIMED` |
| `m-1RB0LA_0RC0RB` | `BB6_holdouts_515` `#358` | `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | `bb6/m-1RB0LA_0RC0RB` | `M1RB0LA0RC0RB` | Halts on `F1` | `UNCLAIMED` |
| `m-1RB---_0LC0RB` | Five Halt Windows (`#387` + twin `#380`) | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | `bb6/m-1RB---_0LC0RB` | `M1RBHHH0LC0RB` | `StackReduction` in `upstream/cryptids` | `UNCLAIMED` |
| `m-1RB1LE_1RC1LF` | Overflow List Map (`#302` + twin `#297`) | `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | `bb6/m-1RB1LE_1RC1LF` | `M1RB1LE1RC1LF` | `StackReduction` in `upstream/cryptids` | `UNCLAIMED` |
| `m-1RB0LD_0LC0RE` | Long-P2 Absorption Odometer (`#363`) | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | `bb6/m-1RB0LD_0LC0RE` | `M1RB0LD0LC0RE` | `OdometerReduction` in `upstream/cryptids` | `UNCLAIMED` |
| `antihydra` | Antihydra (BB(6)) | `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | `bb6/antihydra` | `Antihydra` | Classic BB(6) Collatz-like cryptid | `UNCLAIMED` |

> **Note**: Always verify exact TM standard text directly from `upstream/cryptids` or `bbchallenge` when initializing `problems/<slug>/journal/problem.md`.
