# Handoff Guide — BB(6) Holdout #116 (`1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`)

> Follow repository-wide rules in [`../../AGENTS.md`](../../AGENTS.md) and [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md).

## 1. Current Status
- **Problem**: BB(6) Holdout #116 (`1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`)
- **Lean Library**: [`formal/Holdout116.lean`](../../formal/Holdout116.lean) (`formal/Holdout116/`)
- **Last Verified State**: Consolidated on `main`; 5 Lean modules (`Chain`, `SecondStack`, `HaltSet`, `Micro`, `Parity`), **35 audited theorems**, passing `./scripts/verify_all.sh --problem holdout-116`.

## 2. Verified Facts & Architecture
- `[UPSTREAM-VERIFIED]` Upstream certifies `highLevelNext` on `C0(a, b)` and `C1(a, b, c)` from `C0(0, 3)` (`isHalt_iff_highLevel_acceleration`).
- `[LEAN-LEMMA]` (`formal/Holdout116/SecondStack.lean`): `reachable_good`, `c1_never_halts`, `isHalt_iff_reach_c0_halt` — second stack `c` never empties and `C1` never halts.
- `[LEAN-LEMMA]` (`formal/Holdout116/HaltSet.lean`): `c0_halt_iff`, `isHalt_iff_reach_halt_pair` — exact one-step halting set is `(0, 1)`, `(0, 7)`, `(1, 3)`, or `a ≥ 2` with `b = 2a + 1`.
- `[LEAN-LEMMA]` (`formal/Holdout116/Chain.lean` & `Micro.lean`): exact doubling chain formulas (`c0_chain`, `halts_from_chain_start`) and reflection/push/pop move lemmas (`c0_reflect`, `c1_reflect`, `c0_push`, `c1_pop`).
- `[LEAN-LEMMA]` (`formal/Holdout116/Parity.lean`): **`isHalt_iff_odd_chain_start`** — the machine halts iff its high-level orbit reaches `C0(0, 1)` or `C0(0, 2^(i+4) - 2i - 9)` for some `i` (proves `CONJ-002`).

## 3. Failed Approaches (Do Not Repeat)
- Naive parity invariant alone fails (`experiments/invsearch2.py`): `C1(a, b, c)` exits to `C0` with odd `a` at the exact coincidence where the matching `C0(a, b)` halts.
- Bulk evolution is `β ↦ 2β mod N` on a slowly growing modulus `N`; halting requires a `D = 0` event at `N ∈ {2^(j+3) - 2j - 2 : j odd}`, making final resolution look Collatz-hard (`CONJ-003`).

## 4. Concrete Next Steps
1. Test whether `D = 0` events in `C0` mode satisfy any modular or arithmetic obstruction excluding `N = 2^(j+3) - 2j - 2` for odd `j`.
2. Deep accelerated orbit search past `N = 3.2×10^6` via `experiments/micro116.py` (compiled to C if desired).
