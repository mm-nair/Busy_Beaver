#!/usr/bin/env python3
"""
Phase 6 Probe B: Pure Base-3 Coordinates `(a, d) = (2*x, d)`!
In `(a, d)` coordinates, Holdout #623 has ZERO division/multiplication by 2:
  - C_odd:  (a, d) -> drainB(a - d - 5, d + 3, 5)
  - T_odd:  (a, d) -> drainB(d + 4 - a, a - 1, 3)
  - C_even: (a, d) -> drainB(a - d - 2, d + 2, 2)
  - T_even: (a, d) -> drainB(d + 1 - a, a + 1, 0)
  - T_odd0: (0, d) -> (d - 1, 14)

Let's inspect:
1. `(a_t, d_t)` in standard base 3 and in `{-1, +1, +3}`-ternary (`{1, 2, 3}` bijective-ish ternary)
   for the first 50 steps of the orbit from `(0, 7)` AND for backward halting paths!
2. Exact 3-adic valuation `v_3` of linear combinations `u*a_t + v*d_t + w`, `2*a_t + d_t` (`M_t`), `a_t - d_t`.
3. Test whether ANY small synchronous base-3 DFA (LSB-first or MSB-first) over `(trit(a), trit(d))`
   can separate the orbit `O` from `H_1` (or be inductively closed under `highLevelNext`)!
"""

import sys
sys.path.insert(0, "experiments")
import backward_tree_and_psi_probe as bp


def to_base3(n: int) -> str:
    if n == 0:
        return "0"
    digs = []
    while n > 0:
        digs.append(str(n % 3))
        n //= 3
    return "".join(reversed(digs))


def to_canonical_ternary(b: int) -> str:
    """Digits in single-layer transducer: '+': 3j+1, '-': 3j+2 (-> j+1), '3': 3j+3."""
    if b == 0:
        return "0"
    digs = []
    cur = b
    while cur > 0:
        j, r = divmod(cur - 1, 3)
        if r == 0:
            digs.append("+")
            cur = j
        elif r == 1:
            digs.append("-")
            cur = j + 1
        else:
            digs.append("3")
            cur = j
    return "".join(reversed(digs))


def inspect_base3_orbit(steps: int = 45):
    x, d = 0, 7
    print("=== First 45 Orbit Steps in Pure Base-3 Coordinates (a = 2x, d) ===")
    for t in range(steps):
        a = 2 * x
        m = 2 * a + d
        gap = a - d
        print(
            f"t={t:2d}: a={a:10d} ({to_base3(a):>18s}_3) | "
            f"d={d:10d} ({to_base3(d):>18s}_3) | "
            f"M%9={m%9} (a-d)%9={gap%9}"
        )
        nxt = bp.even_next_forward(x, d)
        assert nxt is not None
        x, d = nxt


def check_word_collisions():
    """
    Encode each pair (a, d) as a padded MSB-first base-3 word over {0,1,2} x {0,1,2} (alphabet size 9).
    Compare 4000 orbit states vs H_1 + backward basin up to M <= 25000!
    Also check all suffixes of length k and prefixes of length k, and check whether ANY orbit word
    shares long prefixes/suffixes with H_1!
    """
    orbit = []
    x, d = 0, 7
    for _ in range(2500):
        orbit.append((2 * x, d))
        x, d = bp.even_next_forward(x, d)

    halt1 = [(2 * hx, hd) for (hx, hd) in bp.generate_halt1_up_to_mass(40000)]

    def joint_lsb_word(a: int, d: int):
        w = []
        ca, cd = a, d
        while ca > 0 or cd > 0:
            w.append((ca % 3, cd % 3))
            ca //= 3
            cd //= 3
        return tuple(w)

    # Check LSB k-suffix coverage of (a, d) in base 3 on orbit vs H_1
    for k in range(1, 6):
        orb_suf = {joint_lsb_word(a, d)[:k] for (a, d) in orbit if a >= 3**k and d >= 3**k}
        h1_suf = {joint_lsb_word(a, d)[:k] for (a, d) in halt1 if a >= 3**k and d >= 3**k}
        # Note: a is ALWAYS even! In base 3, parity is sum of ALL trits, NOT determined by k LSB trits!
        # Wait: that means ALL 3^k LSB trits of `a` can occur even though `a` is even!!
        print(f"\nLSB-{k} joint base-3 (a, d) tuples (out of {9**k}): orbit={len(orb_suf)}, H_1={len(h1_suf)}, overlap={len(orb_suf & h1_suf)}")

    # Check MSB k-prefix coverage of (a, d) ALIGNED AT THE SAME POWER OF 3 (padded to max(len_3(a), len_3(d)))!
    def joint_msb_aligned(a: int, d: int):
        w = list(reversed(joint_lsb_word(a, d)))
        return tuple(w)

    for k in range(1, 5):
        orb_pre = {joint_msb_aligned(a, d)[:k] for (a, d) in orbit if len(joint_msb_aligned(a, d)) >= k}
        h1_pre = {joint_msb_aligned(a, d)[:k] for (a, d) in halt1 if len(joint_msb_aligned(a, d)) >= k}
        # Notice: every H_1 state has a ~ d (within O(log d)), so aligned MSB trits of H_1 have a_top == d_top (up to borrow of 1)!
        print(f"Aligned MSB-{k} joint base-3 (a, d) tuples: orbit={len(orb_pre)}, H_1={len(h1_pre)}, overlap={len(orb_pre & h1_pre)}")
        if k <= 2:
            print(f"  H_1 aligned MSB-{k}: {sorted(h1_pre)}")
            print(f"  Orbit aligned MSB-{k} hitting H_1: {sorted(orb_pre & h1_pre)}")


def check_theta_deltaA_orbit_laws():
    """
    Along the orbit (a_t, d_t), at each step beta_t is fed into drainB(alpha_t, beta_t, delta_t).
    Check ALL arithmetic / 2-adic / 3-adic relations on (alpha_t, beta_t, theta(beta_t), deltaA(beta_t), roundsL(beta_t))
    and compare with H_1 states!
    """
    x, d = 0, 7
    min_margin = 999999
    min_margin_info = None
    for t in range(4000):
        a = 2 * x
        if x == 0 and d % 2 == 1:
            x, d = (d - 1) // 2, 14
            continue
        if d % 2 == 1:
            if a >= d + 5:
                alpha, beta, br = a - d - 5, d + 3, "C_odd"
            else:
                alpha, beta, br = d + 4 - a, a - 1, "T_odd"
        else:
            if a >= d + 2:
                alpha, beta, br = a - d - 2, d + 2, "C_even"
            else:
                alpha, beta, br = d + 1 - a, a + 1, "T_even"
        p, th, da, ma, rl = bp.psi_and_stats(beta)
        margin = alpha - ma
        if margin < min_margin and t >= 5:
            min_margin = margin
            min_margin_info = (t, br, a, d, alpha, beta, ma, rl)
        x, d = bp.even_next_forward(x, d)
    print(f"\nMinimum safety margin `alpha_t - minA(beta_t)` over steps 5..3999: {min_margin}")
    print(f"  Achieved at: {min_margin_info}")


if __name__ == "__main__":
    inspect_base3_orbit(35)
    check_word_collisions()
    check_theta_deltaA_orbit_laws()
