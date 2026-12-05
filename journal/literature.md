# Literature & Prior Work Review

## 1. Machine Identity and Status

- **Standard RLE / TNF**: `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` (written `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA` in Lean module identifiers).
- **Holdout IDs**:
  - Listed as **#623** in the October 24, 2026 `bbchallenge` snapshot (`BB6_holdouts_623.txt`).
  - Seed / tracking ID `133227` (position #470 in the October 30, 2026 `BB6_holdouts_608.txt` list).
  - No individual `wiki.bbchallenge.org` page exists as of December 4, 2026 (both `.../1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` and `.../---1LC` return HTTP 404).
  - **Open / Undecided**: Neither a halting certificate nor a non-halting proof exists in `google-deepmind/cryptids` or `ccz181078/busycoq` (including all 127 open/closed PRs on `ccz181078/busycoq` checked on 2026-12-04).

## 2. Upstream `google-deepmind/cryptids` Formalization

- **Repository**: `https://github.com/google-deepmind/cryptids`
- **Pinned Upstream Commit**: `ab67d842db2f8a93efec9419fcdcb9ed19f495df` (committed 2026-12-03 / 2026-12-04, Lean toolchain `leanprover/lean4:v4.35.0-rc4`, Mathlib rev `1f414401f69059aa7eead47b53ee40bd38455eeb`).
- **Primary File**: `BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean` (1,752 lines).
- **Upstream Kernel-Verified Theorems (`[UPSTREAM-VERIFIED]`)**:
  1. `is_closed_pattern_set : IsClosedPatternSet target ps` — Closure of the 4-counter pattern $D_{\mathrm{cfg}}(a, b, c, d) = 0^\infty\,\mathrm{D}{>}\,(10)^a\,(110)^b\,0^c\,1^d\,0^\infty$ with guard $c \le 1$, entered at $D_{\mathrm{cfg}}(0, 0, 0, 4)$ from `init []`.
  2. `has_collatz_reduction : HasCollatzReduction target`.
  3. `is_valid_acceleration : IsValidAcceleration target start encode next` — Exact simulation over the 6-family `State` (`D0`, `D1`, `H`, `B`, `A_pos`, `A_zero`) starting from `start = .D0 0 0 4`.
  4. `isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start`.
  5. `is_valid_highLevel_acceleration : IsValidAcceleration target highLevelStart highLevelEncode highLevelNext` — Contraction to the 2-counter Poincaré section $D(a, d) := D_{\mathrm{cfg}}(a+1, 0, 1, d) = 0^\infty\,\mathrm{D}{>}\,(10)^{a+1}\,0\,1^d\,0^\infty$ starting from `highLevelStart = .D 0 7` (reached after 66 raw TM steps).
  6. `isHalt_iff_highLevel_acceleration : IsHalt target ↔ CollatzHalts highLevelNext highLevelStart`.
  7. `acceleration_iff_highLevel_acceleration : CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart`.
  8. In `BusyBeaver/BB6/HardnessEvidence.lean`:
     - `halting_state_witness : highLevelNext (.D 1 0) = none`
     - `halting_residue_class (a d : ℕ) (ha : a % 2 = 1) (had : a < d + 3) : highLevelNext (.D a d) = none`
     - `halting_residue_class_diag (k : ℕ) : highLevelNext (.D (2 * k + 1) (2 * k + 1)) = none`
  9. Generic bridge in `BusyBeaver/Calculi/Excursion.lean`:
     - `IsValidAcceleration.isDoesNotHalt_iff` gives constructively (without `Classical.choice` beyond upstream acceleration):
       `IsDoesNotHalt target ↔ ¬ CollatzHalts highLevelNext highLevelStart` (and similarly for `next` / `prevNext`).

- **Upstream Hardness Dossier (`BusyBeaver/BB6/Hardness.lean`, heuristic/unverified commentary)**:
  - Classified under **Shielded single-base exponential cascades**:
    - Trigger: **EQ**
    - Growth: exponential (4-counter $3^n$ cascade)
    - Shield: "full (odd-$a_H$ parity shield blocks every `closes_H_mid` halt)" — **Note**: In `Hardness.lean`, this remark is stated heuristically from simulation ("$756/756$ entries into $H_{\text{mid}}$ have odd $a_H$", simulated horizon $1.5 \times 10^{72}$ raw $D$-visits, heuristic $P(\text{halt}) < 10^{-73}$). Crucially, **upstream has NOT formally proved even the parity shield**, nor has it resolved whether `evalA` (`closes_A_rem_a0_k1`) or odd-$a$ states in `D(a, d)` can ever be reached!
  - Verdict in `Hardness.lean`: *"probviously non-halting; strong `IsDoesNotHalt` candidate."*

## 3. Equivalence with Holdout #568 (`ccz181078/busycoq`)

- **Machine #568**: `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC` (differs from #623 only on transition `F1`: `1LC` instead of `0LA`).
- **`busycoq` (`verify/Eqv_RegularPairs.v`, Module `TM106`, `[UPSTREAM-VERIFIED]` in Rocq)**:
  - Proves `halts tm c0 <-> halts tm' c0` via a 74-state regular-language DFA invariant (`Lemma guarded`) showing that whenever state `F` reads `1` in `tm` (`c0 -[tm]->* (F, (l, 1, r))`), the cell immediately to the left of `F` is always `0` (`exists t, l = [0]*>t`).
  - Why that makes `F1 = 0LA` (#623) and `F1 = 1LC` (#568) step-equivalent:
    - In #623 (`F1 = 0LA`): `... 0 F> 1 ...` (i.e., head on `1`, left neighbor `0`) writes `0`, moves left onto `0` in `A`; `A0 = 1RB` writes `1`, moves right onto `0` in `B`; `B0 = 0RC` writes `0`, moves right in `C` -> net effect from `... 0 [1]_F r`: `... 1 0 >_C r`? Wait — let us check exact direction:
      - Start at `0 [1]_F r`:
      - #623 (`F1 = 0LA`): writes `0` -> `0 [0]_?` moves L -> `[0]_A 0 r` -> `A0=1RB` -> `1 [0]_B r` -> `B0=0RC` -> `1 0 >_C r`? Wait: if it was at `0 [1]_F r`, moving L lands on the `0`, writing `1` overwrites that `0` with `1`, moving R lands on the written `0`, `B0=0RC` leaves `0` and moves R to `r` in `C` -> `1 0 [r]_C`!
      - #568 (`F1 = 1LC`): writes `1`, moves L onto `0` in `C` -> `[0]_C 1 r` -> `C0 = 0RD` -> `0 [1]_D r` -> `D1 = 0LA` -> `[0]_A 0 r` -> `A0 = 1RB` -> `1 [0]_B r` -> `B0 = 0RC` -> `1 0 [r]_C`!!
    - **Both `0 [1]_F r` transitions reach the EXACT SAME configuration `1 0 [r]_C` (in 3 steps for #623 vs 5 steps for #568)!**
  - Furthermore, the existence of this 74-state DFA invariant in `Eqv_RegularPairs.v` is itself a structural clue: `F1` is ALWAYS preceded on the left by `0`!
- In `upstream/cryptids` commit `8d8c93e` (2026-12-03), DeepMind removed the duplicate #568 module *"while proof work continues"*, leaving #623 as the canonical representative. In this research session (`formal/Holdout623/Sibling568.lean`), we formalize a compact 22-state guarded two-DFA bisimulation in Lean 4 proving `IsHalt target568 ↔ IsHalt target` and `IsDoesNotHalt target568 ↔ IsDoesNotHalt target`, and establish `IsClosedPatternSet`, `IsCryptid`, and `IsValidAcceleration` onto `evenNext` for `#568` directly.

## 4. `arXiv:2610.22603` (*At the Limits of Computability*)

- Checked full LaTeX source (`references/arxiv_2610.22603/arxiv.tex`, Oct 19, 2026): #623 was not among the initial 11 machines in the October preprint; it was added in the subsequent expansion of `google-deepmind/cryptids` (commits `c86f158`, `30d3f61`, `5b3b6d7`, `8d8c93e`).

## 5. Sibling Single-Base Exponential Cascades in `BusyBeaver/BB6/Hardness.lean`

Upstream `Hardness.lean` groups 10 unresolved BB(6) machines under **Shielded Single-Base Exponential Cascades** (`#208`?, `#623`, `#644`, `#746`, `#153`, `#464`, `#614`, `#688`, `#693`, etc.), providing certified `highLevelNext` accelerations and 3-line halting-witness lemmas in `HardnessEvidence.lean`, while leaving their parity shields and exponential halting target sets as informal prose commentary:
- **Holdout #746 (`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`)**: Upstream `Hardness.lean` (line 407) and `M_1RB0LF...lean` state heuristically that halting occurs iff the reload section hits $\{4 \cdot 2^n - n - 6\}$. Our formalization (`RelatedCryptids.lean`) proves the even-`b` parity shield and establishes that the exact 0-indexed halting reload set is $\{4 \cdot 2^n - n - 4 \mid n \in \mathbb{N}\} = \{0, 3, 10, 25, 56, \dots\}$ (correcting the `- 6` constant to `- 4`).
- **Holdout #644 (`1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`)**: Upstream `Hardness.lean` (line 387) notes an informal $2^{k+3} - 2k - 5$ cascade condition alongside an even-$c$ parity shield. Our analysis reveals a further $\bmod 4$ congruence obstruction (`4b + 6 ≡ 2 (mod 4)`) that eliminates all odd $k$ and proves secondary `rem = 1` reloads never halt, reducing halting to the pure **base-4** family $E(4 \cdot 4^r - r - 5,\ 8 \cdot 4^r - 2r - 9)$ ($r \ge 1$).
