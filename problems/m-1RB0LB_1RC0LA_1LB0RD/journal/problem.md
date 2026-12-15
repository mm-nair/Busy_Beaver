# Problem Statement — `m-1RB0LB_1RC0LA_1LB0RD` (`#318` & Twin `#140`)

## Machine Specifications

- **Primary (`#318`)**: `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---`
  - `BB6_holdouts_515.txt` ID: `318`
  - `BB6_unsolved_511.txt` line: `315` (ID column `318`)
  - Transition table:
    - `A0 -> 1RB`, `A1 -> 0LB`
    - `B0 -> 1RC`, `B1 -> 0LA`
    - `C0 -> 1LB`, `C1 -> 0RD`
    - `D0 -> 1RE`, `D1 -> 1RD`
    - `E0 -> 1RB`, `E1 -> 1RF`
    - `F0 -> 1LA`, `F1 -> ---` (HALT)

- **Start-State Twin (`#140`)**: `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`
  - `BB6_holdouts_515.txt` ID: `140`
  - `BB6_unsolved_511.txt` line: `139` (ID column `140`)
  - Exact isomorphism: Relabeling states via the 3-cycle `(A -> C, B -> A, C -> B)` maps `#318`'s entire transition table identically to `#140`; the two machines differ only in starting state (`A` vs `B` in `#318`'s labels).

## Tape Encoding (`W | [a_0, a_1, ..., a_{m-1}]`)

On `#318`, after the blank-tape transient settles (by step `198,639`), the left boundary stabilizes into a macro-wall prefix `W` followed to the right by alternating blocks of `0111` runs (`3`-runs) separated by `011111` (`5`-separators), or transiently `01111111` (`7`-separators) during collisions:

- Macro-wall `W` (bitstring left of the first active counter block): `11 (0111)^{16} 011111 (0111)^1 011111` (with infinite `0`s to the left).
- Clean `m`-layer stack `W | [a_0, a_1, ..., a_{m-1}]` represents:
  `0^∞  W  (0111)^{a_0}  011111  (0111)^{a_1}  011111 ... 011111  (0111)^{a_{m-1}}`
- Right-edge entry: head arrives from the right in state `B` (written `<B`) or state `A` (written `<A`) on the rightmost bit of the encoded stack; normal reflection exits right in state `E` (leaving `01` on the boundary) or `B` (leaving `011` on the boundary), which interacts with the infinite blank right half `0^∞` to increment the rightmost stack and re-enter `<B` / `<A`.

## Question

Does `#318` (and/or `#140`) halt from the all-zero blank tape?
