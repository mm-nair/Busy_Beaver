#!/usr/bin/env python3
"""
Phase 6 Probe: Exact O(log M) Backward Inverter `evenNext^{-1}` and Structural Analysis of:
1. `psi` parity-sector images (`Im(psi_even)` and `Im(psi_odd)`), overlap, and exact digit inversion.
2. Complete finite backward trees of 1-step halting states `H_1` (using exact `evenNext^{-1}` including
   both zero-underflow and harmless-underflow predecessors!).
3. Deepest backward chains from `H_1` up to M <= 50,000,000 using exact fast backward search!
   Wait: with exact O(log M) `evenNext^{-1}`, we don't need to enumerate all M^2 states!
   We can generate `H_1` states directly (since `H_1` is thin: only O(M log M) states up to mass M,
   whereas all states is O(M^2)!) and walk backwards in O(log M) per node!
"""

from collections import defaultdict, deque


def psi_and_stats(b: int):
    """Returns (psi(b), theta(b), deltaA(b), minA(b), roundsL(b)) in O(log_3 b)."""
    if b == 0:
        return (0, 0, 0, 0, 0)
    #Iterative stack
    digits = []
    cur = b
    while cur > 0:
        j, r = divmod(cur - 1, 3)
        digits.append((j, r))
        cur = j + 1 if r == 1 else j
    th = 0
    da = 0
    ma = 0
    rl = 0
    for j, r in reversed(digits):
        if r == 0:
            th += 4
            da -= 1
            ma += 1
            rl += 1
        elif r == 1:
            th += 2
            da -= 1
            ma += 1
        else:
            da += 1
            ma = max(0, ma - 1)
            rl += 1
    return (3 * b + th, th, da, ma, rl)


def invert_psi_with_parity(target_psi: int, parity: int):
    """
    Since psi is strictly increasing on {b >= 0 : b % 2 == parity} and 3*b <= psi(b),
    binary search finds the unique b with b % 2 == parity and psi(b) == target_psi in O(log target_psi),
    or returns None if not in image.
    """
    if target_psi < 0 or target_psi % 2 != parity:
        return None
    if target_psi == 0:
        return (0, 0, 0, 0, 0) if parity == 0 else None
    # Search k >= 0 where b = 2*k + parity, 3*b <= target_psi
    hi = (target_psi // 3 - parity) // 2 + 1
    if hi < 0:
        return None
    lo = 0
    while lo <= hi:
        mid = (lo + hi) // 2
        b = 2 * mid + parity
        p, th, da, ma, rl = psi_and_stats(b)
        if p == target_psi:
            return (b, th, da, ma, rl)
        elif p < target_psi:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def drain_b_single(a: int, b: int, d: int):
    u = 0
    while b > 0:
        j, r = divmod(b - 1, 3)
        if r == 0:
            if a == 0:
                return None
            a -= 1
            b = j
            d += 6 * j + 7
        elif r == 1:
            if a == 0:
                u += 1
                b = j
                d += 6 * j + 7
            else:
                a -= 1
                b = j + 1
                d += 6 * j + 5
        else:
            a += 1
            b = j
            d += 6 * j + 9
    return (a, d, u)


def invert_drain_b_all(a_out: int, d_out: int, delta_init: int, b_parity: int):
    """
    Find ALL (a_in, b_in) such that:
      - a_in >= 0, b_in >= 1
      - a_in % 2 == b_parity, b_in % 2 == b_parity
      - drainB(a_in, b_in, delta_init) == some(a_out, d_out)
    Works in fast backward search on (a_cur, b_cur, d_rem) from (a_out, 0, d_out - delta_init)!
    At each backward step from (a', b', d_rem) where d_rem = d_out - d_cur >= 0:
      Forward rules were:
      1) (a, 3*j + 1, d) -> (a - 1, j, d + 6*j + 7) with a >= 1:
         So j = b', a = a' + 1 >= 1, b = 3*b' + 1, d_rem_prev = d_rem - (6*b' + 7)
      2) (0, 3*j + 2, d) -> (0, j, d + 6*j + 7) [UNDERFLOW, requires a' == 0!]:
         So if a' == 0: j = b', a = 0, b = 3*b' + 2, d_rem_prev = d_rem - (6*b' + 7)
      3) (a, 3*j + 2, d) -> (a - 1, j + 1, d + 6*j + 5) with a >= 1 [requires b' >= 1!]:
         So if b' >= 1: j = b' - 1, a = a' + 1 >= 1, b = 3*j + 2 = 3*b' - 1, d_rem_prev = d_rem - (6*j + 5)
      4) (a, 3*j + 3, d) -> (a + 1, j, d + 6*j + 9) with a >= 0 [requires a' >= 1!]:
         So if a' >= 1: j = b', a = a' - 1 >= 0, b = 3*b' + 3, d_rem_prev = d_rem - (6*b' + 9)
    Wait: ALSO note 3*b' <= d_rem holds at EVERY valid intermediate node!
    Because forward remaining steps add >= 3*b_cur to d!
    """
    target_rem = d_out - delta_init
    if target_rem < 0:
        return []
    results = []
    # Stack of (a_cur, b_cur, d_rem)
    stack = [(a_out, 0, target_rem)]
    while stack:
        ac, bc, rem = stack.pop()
        if rem == 0:
            if bc >= 1 and ac % 2 == b_parity and bc % 2 == b_parity:
                results.append((ac, bc))
            continue
        # Pruning: any non-empty forward suffix from bc >= 0 adds at least 3*bc to d!
        # Wait: here we are going BACKWARDS from (ac, bc) to (a_prev, b_prev) with rem_prev = rem - step_cost.
        # In the forward direction, (a_prev, b_prev, d_prev) ->* (a_out, 0, d_out) already happened!
        # Wait: rem is how much d STILL NEEDS TO BE REDUCED going back to delta_init!
        # At each backward step, b_prev ~ 3 * bc, and step_cost ~ 6 * bc + c!
        # Even better: if bc > 0 and 6 * bc + 5 > rem (wait: for rule 3 with j = bc - 1, cost is 6*(bc-1)+5 = 6*bc - 1):
        if 6 * bc - 1 > rem:
            continue
        # Rule 1 backward: j = bc, cost = 6*bc + 7
        c1 = 6 * bc + 7
        if rem >= c1:
            stack.append((ac + 1, 3 * bc + 1, rem - c1))
            # Rule 2 backward (underflow): requires ac == 0, j = bc, cost = 6*bc + 7
            if ac == 0:
                stack.append((0, 3 * bc + 2, rem - c1))
        # Rule 3 backward: requires bc >= 1, j = bc - 1, cost = 6*j + 5 = 6*bc - 1
        if bc >= 1:
            c3 = 6 * bc - 1
            if rem >= c3:
                stack.append((ac + 1, 3 * bc - 1, rem - c3))
        # Rule 4 backward: requires ac >= 1, j = bc, cost = 6*bc + 9
        if ac >= 1:
            c4 = 6 * bc + 9
            if rem >= c4:
                stack.append((ac - 1, 3 * bc + 3, rem - c4))
    return results


def even_next_forward(x: int, d: int):
    if x == 0 and d % 2 == 1:
        return ((d - 1) // 2, 14)
    if d % 2 == 1:
        if 2 * x >= d + 5:
            res = drain_b_single(2 * x - d - 5, d + 3, 5)
        else:
            res = drain_b_single(d + 4 - 2 * x, 2 * x - 1, 3)
    else:
        if 2 * x >= d + 2:
            res = drain_b_single(2 * x - d - 2, d + 2, 2)
        else:
            res = drain_b_single(d + 1 - 2 * x, 2 * x + 1, 0)
    if res is None:
        return None
    return (res[0] // 2, res[1])


def even_predecessors(xp: int, dp: int):
    """Exact set of ALL `(x0, d0)` in EvenState with `evenNext(x0, d0) == (xp, dp)`."""
    preds = []
    a_out = 2 * xp
    # 1) T_odd0: x0 = 0, d0 odd -> ((d0 - 1)//2, 14)
    if dp == 14:
        d0 = 2 * xp + 1
        preds.append((0, d0, "T_odd0"))
    # By `drainB_underflow_a_le` + `drainB_d_ge_three_mul`, EVERY underflowing transition satisfies
    # `3^(2*xp + 2) + 2*delta + 3 <= 2*dp` (so `3^(2*xp + 2) + 3 <= 2*dp`)!
    # Outside that exponentially thin logarithmic strip, ZERO underflows can occur!
    if xp >= 20 or 2 * dp < 3 ** (2 * xp + 2) + 3:
        if dp % 2 == 1:
            # C_odd: delta = 5, b = d0 + 3 (even, >= 4), a = 2*x0 - d0 - 5 >= minA(b)
            inv = invert_psi_with_parity(dp - 5, 0)
            if inv is not None:
                b, th, da, ma, rl = inv
                a = a_out - da
                if b >= 4 and a >= ma:
                    d0 = b - 3
                    x0 = (a + d0 + 5) // 2
                    preds.append((x0, d0, "C_odd"))
            # T_even: delta = 0, b = 2*x0 + 1 (odd, >= 1), a = d0 + 1 - 2*x0 >= max(1, minA(b))
            inv = invert_psi_with_parity(dp, 1)
            if inv is not None:
                b, th, da, ma, rl = inv
                a = a_out - da
                if b >= 1 and a >= ma and a >= 1:
                    x0 = (b - 1) // 2
                    d0 = a + 2 * x0 - 1
                    preds.append((x0, d0, "T_even"))
        else:
            # C_even: delta = 2, b = d0 + 2 (even, >= 2), a = 2*x0 - d0 - 2 >= minA(b)
            inv = invert_psi_with_parity(dp - 2, 0)
            if inv is not None:
                b, th, da, ma, rl = inv
                a = a_out - da
                if b >= 2 and a >= ma:
                    d0 = b - 2
                    x0 = (a + d0 + 2) // 2
                    preds.append((x0, d0, "C_even"))
            # T_odd: delta = 3, b = 2*x0 - 1 (odd, >= 1), a = d0 + 4 - 2*x0 >= max(1, minA(b))
            inv = invert_psi_with_parity(dp - 3, 1)
            if inv is not None:
                b, th, da, ma, rl = inv
                a = a_out - da
                if b >= 1 and a >= ma and a >= 1:
                    x0 = (b + 1) // 2
                    d0 = a + 2 * x0 - 4
                    if d0 >= 0:
                        preds.append((x0, d0, "T_odd"))
        return preds

    # Otherwise dp >= 6*xp + 6: odd underflow count `u` flips `dp % 2`, so check all 4 branches!
    for a, b in invert_drain_b_all(a_out, dp, 5, 0):
        if b >= 4:
            d0 = b - 3
            x0 = (a + d0 + 5) // 2
            preds.append((x0, d0, "C_odd"))
    for a, b in invert_drain_b_all(a_out, dp, 0, 1):
        if b >= 1 and a >= 1:
            x0 = (b - 1) // 2
            d0 = a + 2 * x0 - 1
            preds.append((x0, d0, "T_even"))
    for a, b in invert_drain_b_all(a_out, dp, 2, 0):
        if b >= 2:
            d0 = b - 2
            x0 = (a + d0 + 2) // 2
            preds.append((x0, d0, "C_even"))
    for a, b in invert_drain_b_all(a_out, dp, 3, 1):
        if b >= 1 and a >= 1:
            x0 = (b + 1) // 2
            d0 = a + 2 * x0 - 4
            if d0 >= 0:
                preds.append((x0, d0, "T_odd"))
    return preds


def verify_inverter(max_m: int = 1200):
    forward_map = defaultdict(set)
    for m in range(0, max_m + 1):
        for x in range(0, m // 4 + 1):
            d = m - 4 * x
            res = even_next_forward(x, d)
            if res is not None:
                forward_map[res].add((x, d))
    checked = 0
    for (xp, dp), expected in forward_map.items():
        # Only check targets whose predecessors all have M <= max_m:
        # Since M_pred <= M_target - 1, if 4*xp + dp <= max_m, ALL predecessors have M < max_m!
        if 4 * xp + dp <= max_m:
            got = {(x0, d0) for (x0, d0, _) in even_predecessors(xp, dp)}
            assert got == expected, f"Mismatch at {(xp, dp)}: got {got}, expected {expected}"
            checked += 1
    print(f"[PASS] Exact `even_predecessors` verified 100% against forward enumeration on all {checked} reachable states with M <= {max_m}!")


def generate_halt1_up_to_mass(max_m: int):
    """
    Generate ALL 1-step halting states `evenNext(x, d) == None` with `4*x + d <= max_m`!
    Wait: by `highLevelNext_eq_none_corridor`, halting ONLY occurs when `2*beta > 7 * 3^alpha`,
    so `alpha <= log_3(2*max_m / 7) <= 15`!
    Thus there are ONLY O(max_m * log max_m) candidates near `2*x ~ d`!
    """
    halt1 = []
    max_alpha = int(20)
    # 1) C_odd: d odd, 2*x >= d + 5, alpha = 2*x - d - 5 <= max_alpha
    for d in range(1, max_m + 1, 2):
        for alpha in range(0, max_alpha + 1, 2):
            two_x = d + 5 + alpha
            x = two_x // 2
            if 4 * x + d > max_m:
                break
            if even_next_forward(x, d) is None:
                halt1.append((x, d))
    # 2) T_odd: d odd, x >= 1, 2*x <= d + 3, alpha = d + 4 - 2*x <= max_alpha
    for x in range(1, max_m // 4 + 1):
        for alpha in range(1, max_alpha + 1, 2):
            d = 2 * x - 4 + alpha
            if d < 1:
                continue
            if 4 * x + d > max_m:
                break
            if even_next_forward(x, d) is None:
                halt1.append((x, d))
    # 3) C_even: d even, 2*x >= d + 2, alpha = 2*x - d - 2 <= max_alpha
    for d in range(0, max_m + 1, 2):
        for alpha in range(0, max_alpha + 1, 2):
            two_x = d + 2 + alpha
            x = two_x // 2
            if 4 * x + d > max_m:
                break
            if even_next_forward(x, d) is None:
                halt1.append((x, d))
    # 4) T_even: d even, 2*x <= d, alpha = d + 1 - 2*x <= max_alpha
    for x in range(0, max_m // 4 + 1):
        for alpha in range(1, max_alpha + 1, 2):
            d = 2 * x - 1 + alpha
            if d < 0:
                continue
            if 4 * x + d > max_m:
                break
            if even_next_forward(x, d) is None:
                halt1.append((x, d))
    return halt1


def analyze_complete_backward_trees(max_m: int = 40000):
    halt1 = generate_halt1_up_to_mass(max_m)
    print(f"\nGenerated {len(halt1)} exact H_1 states with M <= {max_m} in O(M log M)!")

    pred_cache = {}

    def get_preds(x: int, d: int):
        key = (x, d)
        if key not in pred_cache:
            pred_cache[key] = even_predecessors(x, d)
        return pred_cache[key]

    # Multi-source BFS backwards from ALL H_1(M <= max_m) to collect the reachable ancestor subgraph!
    # Every node in this subgraph has M < max_m, and we visit each node AT MOST ONCE!
    visited = set(halt1)
    q = deque(halt1)
    hits_0_7 = False
    while q:
        cx, cd = q.popleft()
        if (cx, cd) == (0, 7):
            hits_0_7 = True
        for px, pd, _ in get_preds(cx, cd):
            if (px, pd) not in visited:
                visited.add((px, pd))
                q.append((px, pd))

    # Since evenMass strictly decreases along backward edges, (visited, get_preds) is a finite DAG!
    # Sort visited nodes in increasing order of mass so leaves come first!
    nodes_by_mass = sorted(visited, key=lambda s: 4 * s[0] + s[1])
    max_depth_to_leaf = {}
    best_leaf_path = {}
    goe_leaves = []
    underflow_recovery_nodes = 0

    for x, d in nodes_by_mass:
        if 6 * x + 6 <= d:
            underflow_recovery_nodes += 1
        preds = get_preds(x, d)
        if not preds:
            max_depth_to_leaf[(x, d)] = 0
            best_leaf_path[(x, d)] = [(x, d, "LEAF")]
            goe_leaves.append((x, d))
        else:
            best_p = None
            best_h = -1
            for px, pd, br in preds:
                h_p = max_depth_to_leaf[(px, pd)] + 1
                if h_p > best_h:
                    best_h = h_p
                    best_p = (px, pd, br)
            max_depth_to_leaf[(x, d)] = best_h
            px, pd, br = best_p
            best_leaf_path[(x, d)] = [(x, d, br)] + best_leaf_path[(px, pd)]

    halt_heights = sorted([(max_depth_to_leaf[h], h) for h in halt1], reverse=True)
    height_hist = defaultdict(int)
    for ht, _ in halt_heights:
        height_hist[ht] += 1

    print(f"Hits (0, 7): {hits_0_7}")
    print(f"Total union |evenNext^-*(H_1(M <= {max_m}))|: {len(visited)} (H_1: {len(halt1)}, strict ancestors: {len(visited) - len(halt1)})")
    print(f"Garden-of-Eden leaves in backward trees: {len(goe_leaves)}")
    print(f"Nodes inside recovery cone (6x + 6 <= d): {underflow_recovery_nodes}")
    print(f"Distribution of backward tree height among H_1(M <= {max_m}): {dict(sorted(height_hist.items()))}")
    print(f"Top 5 tallest backward trees (in evenNext steps):")
    for ht, h in halt_heights[:5]:
        path = best_leaf_path[h]
        print(f"  h={h} (M={4*h[0]+h[1]}): height = {ht}, leaf = {path[-1][:2]}")
    top_ht, top_h = halt_heights[0]
    print(f"Deepest backward path from h={top_h} (height {top_ht}):")
    for idx, (nx, nd, br) in enumerate(best_leaf_path[top_h]):
        print(f"  step -{idx:2d}: ({nx:5d}, {nd:5d}) [M={4*nx+nd:6d}, 6x+6<=d:{str(6*nx+6<=nd):5s}] -> next_back via {br}")


def analyze_psi_image_structure():
    """Analyze the arithmetic / base-3 structure of Im(psi_even) and Im(psi_odd)."""
    even_img = set()
    odd_img = set()
    for b in range(0, 6000):
        p, _, _, _, _ = psi_and_stats(b)
        if b % 2 == 0:
            even_img.add(p)
        else:
            odd_img.add(p)
    # Check overlap for odd d': C_odd needs d' - 5 in even_img (b>=4); T_even needs d' in odd_img (b>=1)
    both_odd = 0
    c_only_odd = 0
    t_only_odd = 0
    neither_odd = 0
    for dp in range(21, 10001, 2):
        in_c = (dp - 5) in even_img
        in_t = dp in odd_img
        if in_c and in_t:
            both_odd += 1
        elif in_c:
            c_only_odd += 1
        elif in_t:
            t_only_odd += 1
        else:
            neither_odd += 1
    tot = both_odd + c_only_odd + t_only_odd + neither_odd
    print(f"\nOdd d' in [21, 10000] ({tot} values) predecessor-image breakdown:")
    print(f"  BOTH C_odd & T_even: {both_odd} ({100*both_odd/tot:.2f}%)")
    print(f"  ONLY C_odd:          {c_only_odd} ({100*c_only_odd/tot:.2f}%)")
    print(f"  ONLY T_even:         {t_only_odd} ({100*t_only_odd/tot:.2f}%)")
    print(f"  NEITHER (GoE outside cone!): {neither_odd} ({100*neither_odd/tot:.2f}%)")


if __name__ == "__main__":
    verify_inverter(1200)
    analyze_psi_image_structure()
    analyze_complete_backward_trees(40000)
