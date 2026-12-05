#!/usr/bin/env python3
"""
Phase 5 Probe 2:
1. Track close approaches |w_t - 1/3| = |3*d_t - M_t| / (3*M_t) and margin alpha_t - minA(beta_t)
   over 5,000 evenNext steps from evenStart = .D(0, 7).
2. Test MSB-first (most-significant ternary digit) prefix coverage of (2*x_t, d_t) along the orbit
   vs 1-step halting states and backward basin states.
3. Test joint base-2 / base-3 residue & digit-sum invariants (v_2, v_3, popcount_2, sum_digits_3,
   {-1,+1,+3} digit counts) along the orbit vs backward basin.
"""

import math


def drain_b_fast(a: int, b: int, d: int):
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


def min_a_fast(b: int) -> int:
    # Compute minA(b) bottom-up along the unique {-1,+1,+3} chain
    ops = []
    while b > 0:
        j, r = divmod(b - 1, 3)
        ops.append(r)
        if r == 1:
            b = j + 1
        else:
            b = j
    m = 0
    for r in reversed(ops):
        if r == 0:
            m = m + 1
        elif r == 1:
            m = m + 1
        else:
            m = max(0, m - 1)
    return m


def step_params(x: int, d: int):
    """Returns (branch, alpha, beta, delta) or ('T_odd0', None, None, None)."""
    if x == 0 and d % 2 == 1:
        return ("T_odd0", None, None, None)
    if d % 2 == 1:
        if 2 * x >= d + 5:
            return ("C_odd", 2 * x - d - 5, d + 3, 5)
        return ("T_odd", d + 4 - 2 * x, 2 * x - 1, 3)
    else:
        if 2 * x >= d + 2:
            return ("C_even", 2 * x - d - 2, d + 2, 2)
        return ("T_even", d + 1 - 2 * x, 2 * x + 1, 0)


def to_base3_msb(n: int, length: int):
    digs = []
    for _ in range(length):
        digs.append(n % 3)
        n //= 3
    assert n == 0
    return tuple(reversed(digs))


def run_orbit_analysis(steps: int = 4000):
    x, d = 0, 7
    records = []
    best_rel_gap = 1.0
    close_approaches = []

    for t in range(steps):
        M = 4 * x + d
        br, alpha, beta, delta = step_params(x, d)
        rel_gap = abs(2 * x - d) / M if M > 0 else 0.0
        if t >= 1 and rel_gap < best_rel_gap:
            best_rel_gap = rel_gap
            ma = min_a_fast(beta) if beta is not None else 0
            close_approaches.append((t, br, rel_gap, round(math.log(M, 3), 2), alpha, ma))

        records.append((t, x, d, br, alpha, beta))
        if br == "T_odd0":
            x, d = (d - 1) // 2, 14
        else:
            res = drain_b_fast(alpha, beta, delta)
            assert res is not None, f"Halted at step {t}!"
            a1, d1, u = res
            assert u == 0, f"Harmless underflow at step {t}: u={u}!"
            x, d = a1 // 2, d1

    print(f"[PASS] Simulated {steps} evenNext steps from (0, 7) with ZERO underflows.")
    print("\n--- Record Close Approaches to w = 1/3 (|2x - d| / M) ---")
    for t, br, rg, log3m, al, ma in close_approaches:
        print(f"  step {t:4d} ({br:6s}): |2x-d|/M = {rg:.8f} (1/{1/rg if rg>0 else 0:.1f}), log3(M)={log3m}, alpha_bits~={al.bit_length() if al else 0}, minA={ma}")

    # MSB base-3 joint prefix test: align (2*x, d) to common base-3 length L = ceil(log_3(max(2x, d)+1))
    for k in [1, 2, 3]:
        msb_pairs = set()
        for t, ox, od, br, _, _ in records[5:]:
            top_val = max(2 * ox, od)
            L = 0
            tmp = top_val
            while tmp > 0:
                L += 1
                tmp //= 3
            if L < k:
                continue
            shift = 3 ** (L - k)
            p2x = (2 * ox) // shift
            pd = od // shift
            msb_pairs.add((p2x, pd))
        # Valid pairs have max(p2x, pd) >= 3^(k-1), so count is 3^(2k) - 3^(2(k-1))
        total_valid = 3 ** (2 * k) - 3 ** (2 * (k - 1))
        diag_pairs = {(p, p) for p in range(3 ** (k - 1), 3 ** k)}
        print(f"\nMSB base-3 top-{k}-digit pairs (p_2x, p_d): orbit hits {len(msb_pairs)}/{total_valid}; hits diagonal p_2x==p_d: {len(msb_pairs & diag_pairs)}/{len(diag_pairs)} {sorted(msb_pairs & diag_pairs)}")

    # Joint base-2 / base-3 invariants test on orbit (t >= 5)
    v2_x = {((ox & -ox).bit_length() - 1) if ox > 0 else -1 for _, ox, _, _, _, _ in records[5:]}
    v2_gap = {((abs(2 * ox - od) & -abs(2 * ox - od)).bit_length() - 1) if 2 * ox != od else -1 for _, ox, od, _, _, _ in records[5:]}
    pop2_mod = {(bin(ox).count("1") % 6, bin(od).count("1") % 6) for _, ox, od, _, _, _ in records[5:]}
    print(f"\nv_2(x) values seen (max): {sorted(v for v in v2_x if v <= 10)} ... max={max(v2_x)}")
    print(f"v_2(|2x - d|) values seen (<=10): {sorted(v for v in v2_gap if v <= 10)} ... max={max(v2_gap)}")
    print(f"(popcount_2(x) mod 6, popcount_2(d) mod 6) coverage: {len(pop2_mod)}/36")


if __name__ == "__main__":
    run_orbit_analysis(4000)
