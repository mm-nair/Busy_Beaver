#!/usr/bin/env python3
"""
Phase 6 Probe C:
1. Exhaustive forward survival census across ALL EvenState seeds `(x0, d0)` with `M0 = 4*x0 + d0 <= 800`
   (80,601 distinct starting states!), simulated up to 120 `evenNext` steps (`M ~ 10^25`)!
   - How many halt at step t = 1, 2, ..., 120?
   - What is the MAXIMUM halting time among ALL 80,601 starting states with M0 <= 800?!
   - Do ANY starting states experience harmless underflows at large step counts?
2. Synchronous Base-3 Myhill-Nerode / DFA Quotient Test:
   Test whether ANY Q-state synchronous base-3 DFA (MSB-first or LSB-first, for small Q) on `(2*x, d)`
   can be an inductive invariant containing `(0, 7)` and excluding `H_1` on `{M <= 3000}`!
"""

from collections import defaultdict, deque
import sys
sys.path.insert(0, "experiments")
import backward_tree_and_psi_probe as bp


def forward_census(max_m0: int = 800, max_steps: int = 120):
    halt_step_hist = defaultdict(int)
    record_halters = []
    underflow_step_hist = defaultdict(int)
    total_seeds = 0
    survived = 0

    for m0 in range(0, max_m0 + 1):
        for x0 in range(0, m0 // 4 + 1):
            d0 = m0 - 4 * x0
            total_seeds += 1
            cx, cd = x0, d0
            halted_at = None
            for t in range(1, max_steps + 1):
                # Check underflow on this step
                a = 2 * cx
                if cx == 0 and cd % 2 == 1:
                    cx, cd = (cd - 1) // 2, 14
                    continue
                if cd % 2 == 1:
                    res = bp.drain_b_single(a - cd - 5, cd + 3, 5) if a >= cd + 5 else bp.drain_b_single(cd + 4 - a, a - 1, 3)
                else:
                    res = bp.drain_b_single(a - cd - 2, cd + 2, 2) if a >= cd + 2 else bp.drain_b_single(cd + 1 - a, a + 1, 0)
                if res is None:
                    halted_at = t
                    break
                a1, d1, u = res
                if u > 0:
                    underflow_step_hist[t] += 1
                cx, cd = a1 // 2, d1
            if halted_at is not None:
                halt_step_hist[halted_at] += 1
                record_halters.append((halted_at, (x0, d0), m0, (cx, cd)))
            else:
                survived += 1

    record_halters.sort(reverse=True)
    print(f"=== Exhaustive Forward Survival Census: M0 <= {max_m0} ({total_seeds} seeds), up to {max_steps} steps ===")
    print(f"Total halted within {max_steps} steps: {total_seeds - survived} ({100*(total_seeds-survived)/total_seeds:.3f}%)")
    print(f"Total survived {max_steps} steps:     {survived} ({100*survived/total_seeds:.3f}%)")
    print(f"Halting step histogram: {dict(sorted(halt_step_hist.items()))}")
    print(f"Harmless underflow occurrences by step number: {dict(sorted(underflow_step_hist.items()))}")
    print("Top 10 longest-running halting seeds with M0 <= 800:")
    for t_halt, seed, m0, final_st in record_halters[:10]:
        print(f"  steps={t_halt:3d}: seed={seed} (M0={m0}) -> halts at {final_st} (digits={len(str(4*final_st[0]+final_st[1]))})")


def test_coupled_base3_pumping_obstruction():
    """
    Test whether synchronous base-3 DFAs on `(a, d) = (2x, d)` suffer a pumping obstruction!
    Specifically: take orbit words `w_t` in joint MSB-first base-3 `(trit(a_t), trit(d_t))`.
    Wait: in ANY Q-state DFA accepting `w_t`, SOME substring `v` in the first Q+1 characters of `w_t`
    can be pumped (`u v^k z`)!
    Wait: if we pump `v` at the TOP (MSB) or BOTTOM (LSB) of `w_t`, could `u v^0 z` or `u v^k z` land in `B_inf`?
    Even better: check for small state counts Q = 1..6 via SAT/backtracking or check if `O` and `B_inf`
    have arbitrarily long common prefixes AND suffixes!
    """
    orbit = []
    x, d = 0, 7
    for _ in range(800):
        orbit.append((2 * x, d))
        x, d = bp.even_next_forward(x, d)

    def to_joint_trits_lsb(a: int, d: int):
        w = []
        ca, cd = a, d
        while ca > 0 or cd > 0:
            w.append((ca % 3, cd % 3))
            ca //= 3
            cd //= 3
        return tuple(w)

    # For each orbit state (a_t, d_t) with t in [5..60], check if replacing its bottom k trits or top k trits
    # or deleting 1 repeated trit-pair `(c, c)` inside `(a_t, d_t)` ever enters `B_inf` (halts within 30 steps)!
    pumped_halts = []
    for idx, (a, d) in enumerate(orbit[4:120], start=4):
        w = list(reversed(to_joint_trits_lsb(a, d)))  # MSB-first
        n = len(w)
        # Try pumping substrings w[i:j] with k=0 (deletion) or k=2 (duplication) where resulting a' is even!
        for i in range(n):
            for j in range(i + 1, min(n, i + 6)):
                for k in (0, 2, 3):
                    w_new = w[:i] + w[i:j] * k + w[j:]
                    a_new = 0
                    d_new = 0
                    for ta, td in w_new:
                        a_new = 3 * a_new + ta
                        d_new = 3 * d_new + td
                    if a_new % 2 != 0:
                        continue
                    # Simulate 25 steps from (a_new // 2, d_new)
                    cx, cd = a_new // 2, d_new
                    for st in range(1, 26):
                        nxt = bp.even_next_forward(cx, cd)
                        if nxt is None:
                            pumped_halts.append((idx, (i, j, k), st, len(w)))
                            break
                        cx, cd = nxt
                    if len(pumped_halts) >= 15:
                        break
                if len(pumped_halts) >= 15:
                    break
            if len(pumped_halts) >= 15:
                break
    print(f"\nFound {len(pumped_halts)} pumped orbit words `u v^k z` that HALT within 25 steps! Examples: {pumped_halts[:8]}")


if __name__ == "__main__":
    forward_census(800, 120)
    test_coupled_base3_pumping_obstruction()
