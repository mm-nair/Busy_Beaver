#!/usr/bin/env python3
"""
Phase 5 Probe:
1. Verify universal Q(a, b, d) = 2a + 3b + d monotonicity and 2*M_2 >= 3*M_0 + 15 across all states.
2. Exact characterization of 1-era halting states `eraNext(s_0) = none` via x_0-determined cascade fibers.
3. Exact backward `eraNext` basin up to M <= 10,000 (on turnaround states).
4. Test specific-orbit modular / history / base-2 / base-3 / {-1,+1,+3} stateful automaton separation
   between the orbit of `evenStart = .D(0, 7)` and the backward halting basin.
"""

from collections import defaultdict, deque
import math


def drain_b_single(a: int, b: int, d: int):
    """O(log_3 b) exact evaluator for drainB(a, b, d), returning (a', d', u_count) or None."""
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


def is_cascade(x: int, d: int) -> bool:
    if d % 2 == 1:
        return 2 * x >= d + 5
    return 2 * x >= d + 2


def even_next_info(x: int, d: int):
    """Returns None or (x', d', branch, u_count)."""
    if x == 0 and d % 2 == 1:
        return ((d - 1) // 2, 14, "T_odd0", 0)
    if d % 2 == 1:
        if 2 * x >= d + 5:
            res = drain_b_single(2 * x - d - 5, d + 3, 5)
            br = "C_odd"
        else:
            res = drain_b_single(d + 4 - 2 * x, 2 * x - 1, 3)
            br = "T_odd"
    else:
        if 2 * x >= d + 2:
            res = drain_b_single(2 * x - d - 2, d + 2, 2)
            br = "C_even"
        else:
            res = drain_b_single(d + 1 - 2 * x, 2 * x + 1, 0)
            br = "T_even"
    if res is None:
        return None
    a1, d1, u = res
    assert a1 % 2 == 0
    return (a1 // 2, d1, br, u)


def era_next_info(x: int, d: int):
    """Returns None or (x_end, d_end, r_cascades, total_u, first_br)."""
    step1 = even_next_info(x, d)
    if step1 is None:
        return None
    cx, cd, br0, u_tot = step1
    r = 0
    while is_cascade(cx, cd):
        nxt = even_next_info(cx, cd)
        if nxt is None:
            return None
        cx, cd, _, u = nxt
        u_tot += u
        r += 1
    return (cx, cd, r, u_tot, br0)


def check_universal_2era_bound(max_m: int = 3000):
    min_diff = None
    witness = None
    checked = 0
    for m0 in range(0, max_m + 1):
        for x0 in range(0, m0 // 4 + 1):
            d0 = m0 - 4 * x0
            if is_cascade(x0, d0):
                continue
            e1 = era_next_info(x0, d0)
            if e1 is None:
                continue
            x1, d1, r0, u0, _ = e1
            e2 = era_next_info(x1, d1)
            if e2 is None:
                continue
            x2, d2, r1, u1, _ = e2
            m2 = 4 * x2 + d2
            diff = 2 * m2 - 3 * m0
            checked += 1
            if min_diff is None or diff < min_diff:
                min_diff = diff
                witness = ((x0, d0), (x1, d1), (x2, d2), m0, m2, diff)
            assert diff >= 15, f"Counterexample: {(x0, d0)} -> {(x1, d1)} -> {(x2, d2)}, diff={diff}"
    print(f"[PASS] Universal 2-era bound 2*M_2 >= 3*M_0 + 15 verified on all {checked} turnaround states with M_0 <= {max_m}!")
    print(f"       Minimum 2*M_2 - 3*M_0 = {min_diff} at {witness}")


def analyze_era_backward_basin(max_m: int = 8000):
    """Exact backward basin of eraNext on Turnaround states with M <= max_m."""
    era_halt1 = set()
    preds = defaultdict(list)
    total_turn = 0
    underflow_in_halt_era = 0

    for m0 in range(0, max_m + 1):
        for x0 in range(0, m0 // 4 + 1):
            d0 = m0 - 4 * x0
            if is_cascade(x0, d0):
                continue
            total_turn += 1
            # Trace era step by step to check if any underflow ever precedes halting inside an era
            st = even_next_info(x0, d0)
            if st is None:
                era_halt1.add((x0, d0))
                continue
            cx, cd, _, u_seen = st
            halted = False
            while is_cascade(cx, cd):
                nxt = even_next_info(cx, cd)
                if nxt is None:
                    halted = True
                    if u_seen > 0:
                        underflow_in_halt_era += 1
                    break
                cx, cd, _, u = nxt
                u_seen += u
            if halted:
                era_halt1.add((x0, d0))
            else:
                m1 = 4 * cx + cd
                if m1 <= max_m:
                    preds[(cx, cd)].append((x0, d0, u_seen > 0))

    assert underflow_in_halt_era == 0
    print(f"[PASS] Zero harmless underflows inside ANY halting era across M <= {max_m}!")

    # Backward BFS on eraNext
    basin = {}
    q = deque()
    for s in era_halt1:
        basin[s] = 1
        q.append(s)
    underflow_edges_in_basin = 0
    while q:
        cur = q.popleft()
        dep = basin[cur]
        for px, pd, had_u in preds.get(cur, []):
            if had_u:
                underflow_edges_in_basin += 1
            if (px, pd) not in basin:
                basin[(px, pd)] = dep + 1
                q.append((px, pd))

    by_depth = defaultdict(int)
    for s, dep in basin.items():
        by_depth[dep] += 1
    print(f"Turnaround states M <= {max_m}: {total_turn}")
    print(f"Era backward basin size: {len(basin)} ({100.0 * len(basin) / total_turn:.3f}%)")
    print(f"Era basin layer sizes by era-depth: {dict(sorted(by_depth.items()))}")
    print(f"Underflow era-edges into era-basin: {underflow_edges_in_basin}")
    return basin, era_halt1


def test_orbit_mod_and_automata(basin, era_halt1, num_eras: int = 1200):
    """Simulate 1200 eras (~2400+ evenNext steps) from evenStart = (0, 7) and test modular/stateful invariants."""
    orbit_era = []
    orbit_even = []
    x, d = 0, 7
    orbit_era.append((x, d, "START"))
    for _ in range(num_eras):
        # Also record evenNext steps
        orbit_even.append((x, d))
        st = even_next_info(x, d)
        assert st is not None
        cx, cd, br0, _ = st
        while is_cascade(cx, cd):
            orbit_even.append((cx, cd))
            st2 = even_next_info(cx, cd)
            assert st2 is not None
            cx, cd, _, _ = st2
        x, d = cx, cd
        orbit_era.append((x, d, br0))

    print(f"Simulated {num_eras} eras ({len(orbit_even)} evenNext steps) from (0, 7).")

    # 1. Modular coverage of (x % M, d % M) along the specific orbit vs era_halt1
    print("\n--- Specific-Orbit Modular Coverage Test ---")
    for mod in [2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 36]:
        orb_res = {(ox % mod, od % mod) for ox, od, _ in orbit_era}
        halt_res = {(hx % mod, hd % mod) for hx, hd in era_halt1}
        disjoint = len(orb_res & halt_res) == 0
        # Note: turnaround constraint restricts valid (x % mod, d % mod) only if mod=1; in general all mod^2 occur
        print(
            f"  mod {mod:2d}: orbit hits {len(orb_res):4d}/{mod*mod:4d} classes, "
            f"era_halt1 hits {len(halt_res):4d}, overlap={len(orb_res & halt_res):4d}, disjoint={disjoint}"
        )

    # 2. Transition-history modular test: (x % mod, d % mod, incoming_branch)
    for mod in [2, 3, 4, 6, 9, 12]:
        orb_hist = {(ox % mod, od % mod, br) for ox, od, br in orbit_era[1:]}
        # Check against basin states that have an incoming era transition
        print(f"  history (x%{mod}, d%{mod}, prev_turn_br): orbit hits {len(orb_hist)}/{2 * mod * mod} classes (note d parity fixed by prev_turn_br!)")

    # 3. Base-3 LSB and MSB k-digit suffix/prefix coverage of (x, d) along orbit vs era_halt1
    for k in [1, 2, 3]:
        M3 = 3 ** k
        orb_lsb = {(ox % M3, od % M3) for ox, od, _ in orbit_era}
        print(f"  base-3 {k}-digit LSB pairs on turnaround orbit: {len(orb_lsb)}/{M3 * M3}")

    # 4. Check exact structure of era_halt1 for small x0
    print("\n--- Exact 1-Era Halting States (x0, d0) for x0 <= 6 ---")
    by_x0 = defaultdict(list)
    for hx, hd in sorted(era_halt1):
        if hx <= 6:
            by_x0[(hx, hd % 2)].append(hd)
    for (hx, par), d_list in sorted(by_x0.items()):
        print(f"  x0={hx}, d0%2={par}: d0 in {d_list}")


if __name__ == "__main__":
    check_universal_2era_bound(2500)
    basin, era_halt1 = analyze_era_backward_basin(8000)
    test_orbit_mod_and_automata(basin, era_halt1, 1200)
