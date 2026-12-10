# Handoff Guide — BB(6) Odometer Stack-Digit Holdout (`1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`)

> Follow repository-wide rules in [`../../AGENTS.md`](../../AGENTS.md) and [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md).

## 1. Current Status
- **Problem**: BB(6) Odometer Stack-Digit Holdout (`1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`)
- **Lean Library**: `formal/Odom1RB1RF.lean` (`formal/Odom1RB1RF/`)
- **Last Verified State**: *(update before ending every session)*

## 2. Verified Facts & Architecture
- *(summarize proven reductions, invariants, and counterexamples with exact file/theorem names)*

## 3. Failed Approaches (Do Not Repeat)
- *(summarize falsified hypotheses and link `journal/failed_approaches.md`)*

## 4. Concrete Next Steps
1. *(prioritized next step)*
2. *(prioritized next step)*

---

## Migrated Session Notes (from prior Codex investigation)

## Stack holdout continuation

For `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`, the upstream blank-tape reduction starts at the digit list `[0]`. The new module `formal/Holdout623/StackDigitScan.lean` proves `highLevelNext_eq_nextDigits` on every natural-number digit list. Both outcomes of the scan are now explicit without the auxiliary bit stack. The root build audits both new theorems.

When the first digit outside the prefix of twos and threes is one, the scan prefixes a two, copies each prefix two, replaces each prefix three by one followed by zero, and increments the head of the remaining tail. At end of input the same rule omits the tail increment. When the scan stops at zero after a nonempty prefix, it outputs a three, a two, and the prefix without its last digit, then increments the head of the remaining tail twice or three times according as the dropped digit was two or three. Each increment of an empty tail produces a singleton zero. See the Lean definition for an empty prefix and for scanned digits above three.

Unrestricted backward preimages cannot stabilize at a finite depth. For every `n`, `arbitrarily_delayed_halt` gives a stack consisting of a one, exactly `n` zeros, and a three. It first produces a four after `n + 1` scans and halts one scan later. This also gives a witness if the backward target is any stack containing a digit above three. The theorem concerns arbitrary starting stacks. Blank-tape reachability is open.

For an orbit-specific approach, inspect returns to stacks headed by three. In the initial returns the interior runs of twos between threes frequently have length one modulo three. That condition alone fails to be inductive even if the final run is even and the stack ends in one. Starting from `32323221`, the ninth scan gives a three, eleven twos, a three and a one. The next research question is which constraints on *consecutive* gaps the actual returns preserve when two threes meet. A proof allowing a run of only two-prefixed outputs forever must also cover the case where no next return occurs.

The event probe in `experiments/stack_digit_collision_probe.py` treats a three, a one followed by zero, and a one as the three successive phases of a marker. A visit in phase zero passes a visit to the next marker. Every third visit consumes one following two. The probe jumps to the first exhausted gap or exposed tail, then applies one ordinary scan. It compares each jump with individual scans on all 19,531 inputs of length at most six over digits zero through four. From the blank start, 8,015 three-headed returns in 20,000 interactions had interior gaps one modulo three. The jump formula has computational checks only.

There is a stronger counterexample than the nine-step one above. Start with a three, four twos, a three, seven twos, a three and a final one. This stack has the observed interior congruences and an even final gap of zero. Both the event probe and ordinary repeated single scans first halt after 14,981 scans. Thus those gap restrictions alone cannot imply safety even if return shapes are allowed to change. A new constraint has to distinguish that stack from actual returns or handle its fatal descendants explicitly.

Further orbit-specific test found that every three-headed return with at least two threes among the first 20,000 interactions satisfies the stronger bound `firstGap >= 3^(numberOfThrees - 1) + 1`. This remains computational evidence. It is insufficient together with the observed gap congruences and even terminal gap. The stack with three-headed gaps `[28, 1, 2]` and a final one halts within 90 collision events, despite satisfying those initial restrictions. The first gap bound should be studied together with the constraints on the following gaps.

The stronger halting seed preserves both the gap congruences and first-gap bound through sixteen successive returns. Its first failing return starts from gaps `[82,217,445,40,0]` with a final one. In exactly 258 scans it returns to gaps `[449,433,35]` with a final one. The first gap is now two modulo three and the terminal gap is odd. This is checked both with individual scans and five collision events in `check_tail_reset_counterexample`. The collision event lengths are 1, 162, 81, 5, 9. After the first three events the phase-one gaps are `[1,190,436,37]` after 244 leading twos, with a zero tail. The fourth event merges markers near the left end. Thus a useful next target is a condition on the phase counters when an empty tail becomes zero, sufficient to prevent this merging from destroying the gap congruences.

Weighted modular sums of return gaps with weights `b^i`, for `b ∈ {-3,-2,-1,1,2,3}` and moduli `2,3,4,5,7,8,9,16,27`, yielded only the already-known first-gap congruence in the 20,000-interaction sample. No new invariant resulted.

The blank-tape gap congruence conjecture is now falsified computationally at collision interaction 124,075 (one-based). The first gap becomes two modulo three and the last gap becomes 82,162,425, which is odd. The search has continued past 270,000 interactions without halting. This changes the research target from preserving the proposed congruences to following and verifying the exceptional branch.

The violating transition is saved in `/tmp/stack_violation.json`. It has 213 markers and a zero tail. The minimum event is the tail visit, before any marker collision. The leading run of twos is two modulo three and the elapsed scan count is divisible by three, so the new first gap is also two modulo three. The enormous jump has computational validation of the general algorithm, but has not been individually replayed or formally certified. The prior tail-reset counterexample remains valid, but its collision mechanism does not explain every failure.

A live checkpointed search was launched using `nix develop -c python /tmp/stack_follow.py`, tool session 98560. It runs to one million collision events or a halt, writing `/tmp/stack_reset_checkpoint.json` every 10,000 events. The checkpoint contains the next interaction index, exact high-level scan count, and compressed runs. Poll that session before restarting. A halt writes `/tmp/stack_halt.json` with its predecessor. The current runner started from the independently saved checkpoint at interaction 120,001. The earlier search from blank tape stopped at the first congruence failure. Both scripts derive from `experiments/stack_digit_collision_probe.py`.

Additional jump cross-checks passed on 600 random mixed-phase configurations and 100 configurations with gaps scaled by powers of three to force deep collisions. The latter compared jumps of up to 2,141 scans with ordinary scans. These are finite software checks.
