#!/usr/bin/env python3
"""
Phase 6 Probe: Exact Parametric 1-Era Halting Fiber Formula & Orbit Separation Analysis

Verifies the exact closed-form characterization of `eraNext (.D x0 d0) = none`:
For every Turnaround state s0 = (x0, d0) with parity p = d0 % 2, define:
  - d_1(x0, p) = 14 if (x0 == 0 and p == 1) else psi(2*x0 + 1 - 2*p) + 3*p
  - d_{j+1}(x0, p) = tauCas(d_j(x0, p)) = psi(d_j + 2 + (d_j % 2)) + 2 + 3*(d_j % 2)
  - beta_0(x0, p) = 2*x0 + 1 - 2*p
  - beta_j(x0, p) = d_j + 2 + (d_j % 2)  for j >= 1
  - Base(x0, p, r) = Shift0(x0, p) + sum_{j=1}^r (d_j + 2 + 3*(d_j % 2)) - sum_{j=1}^{r-1} deltaA(beta_j)
    where Shift0(0, 1) = 1 and Shift0(x0, p) = 2*x0 - (1 + 3*p) - deltaA(beta_0) otherwise.
"""

from __future__ import annotations
from typing import Dict, List, Optional, Tuple


def psi_and_stats(b: int) -> Tuple[int, int, int, int, int]:
    """Iterative O(log_3 b) computation of (psi(b), theta(b), deltaA(b), minA(b), roundsL(b))."""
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


def drain_b_single(a: int, b: int, d: int) -> Optional[Tuple[int, int]]:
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
    return (a, d)


def drain_b_fast(a: int, b: int, d: int) -> Optional[Tuple[int, int]]:
    p, th, da, ma, rl = psi_and_stats(b)
    if a >= ma:
        return (a + da, p + d)
    return drain_b_single(a, b, d)


def is_cascade(x: int, d: int) -> bool:
    if d % 2 == 1:
        return 2 * x >= d + 5
    return 2 * x >= d + 2


def even_next(x: int, d: int) -> Optional[Tuple[int, int]]:
    if x == 0 and d % 2 == 1:
        return ((d - 1) // 2, 14)
    if d % 2 == 1 and 2 * x >= d + 5:
        res = drain_b_fast(2 * x - d - 5, d + 3, 5)
    elif d % 2 == 1:
        res = drain_b_fast(d + 4 - 2 * x, 2 * x - 1, 3)
    elif 2 * x >= d + 2:
        res = drain_b_fast(2 * x - d - 2, d + 2, 2)
    else:
        res = drain_b_fast(d + 1 - 2 * x, 2 * x + 1, 0)
    if res is None:
        return None
    return (res[0] // 2, res[1])


def era_next_with_r(x0: int, d0: int) -> Tuple[Optional[Tuple[int, int]], int]:
    """Returns (eraNext(x0, d0), r) where r is number of cascade steps executed (or step of halt)."""
    s1 = even_next(x0, d0)
    if s1 is None:
        return (None, 0)
    x, d = s1
    r = 0
    while is_cascade(x, d):
        r += 1
        sn = even_next(x, d)
        if sn is None:
            return (None, r)
        x, d = sn
    return ((x, d), r)


def halt_alphas(beta: int) -> List[int]:
    """All alpha >= 0 with alpha % 2 == beta % 2 and drainB(alpha, beta, 0) is None."""
    _, _, _, ma, _ = psi_and_stats(beta)
    out = []
    for alpha in range(beta % 2, ma, 2):
        if drain_b_single(alpha, beta, 0) is None:
            out.append(alpha)
    return out


def fiber_base_and_beta(x0: int, p: int, r: int) -> Tuple[int, int, bool]:
    """
    Computes (Base(x0, p, r), beta_r(x0, p), earlier_ok_for_zero_alpha) for r >= 1,
    and also returns the minimum d0 needed so that ALL earlier steps 0..r-1 have NoUnderflowAt!
    """
    assert r >= 1
    min_d0_no_under = 0
    if x0 == 0 and p == 1:
        shift = 1
        d = 14
    else:
        beta0 = 2 * x0 + 1 - 2 * p
        p0, _, da0, ma0, _ = psi_and_stats(beta0)
        # Step 0 NoUnderflowAt: d0 + (1 + 3*p) - 2*x0 >= ma0
        min_d0_no_under = max(min_d0_no_under, 2 * x0 - (1 + 3 * p) + ma0)
        shift = 2 * x0 - (1 + 3 * p) - da0
        d = p0 + 3 * p

    for j in range(1, r):
        q = d % 2
        betaj = d + 2 + q
        pj, _, daj, maj, _ = psi_and_stats(betaj)
        # Step j is Cascade and NoUnderflowAt: 2*x_j - (d + 2 + 3*q) >= maj
        # Since 2*x_j = d0 - shift, this requires d0 >= shift + d + 2 + 3*q + maj
        min_d0_no_under = max(min_d0_no_under, shift + d + 2 + 3 * q + maj)
        shift += (d + 2 + 3 * q) - daj
        d = pj + 2 + 3 * q

    qr = d % 2
    betar = d + 2 + qr
    base = shift + (d + 2 + 3 * qr)
    return (base, betar, base >= min_d0_no_under)


def predicted_era_halts_for_x0_p(x0: int, p: int, d_max: int) -> Dict[int, int]:
    preds: Dict[int, int] = {}
    if p == 1:
        d_min = 1 if x0 == 0 else max(1, 2 * x0 - 3)
    else:
        d_min = 2 * x0

    if x0 >= 1:
        beta0 = 2 * x0 + 1 - 2 * p
        for a0 in halt_alphas(beta0):
            d0 = a0 + 2 * x0 - (1 + 3 * p)
            if d_min <= d0 <= d_max and d0 % 2 == p:
                preds[d0] = 0

    r = 1
    while True:
        base, betar, always_no_under = fiber_base_and_beta(x0, p, r)
        assert always_no_under, f"Earlier underflow possible at x0={x0}, p={p}, r={r}!"
        if base > d_max:
            break
        for ar in halt_alphas(betar):
            d0 = base + ar
            if d_min <= d0 <= d_max and d0 % 2 == p:
                assert d0 not in preds, f"Overlap at x0={x0}, p={p}, d0={d0}!"
                preds[d0] = r
        r += 1
    return preds


def main() -> None:
    print("=== 1. Exhaustive Verification of Exact Parametric Era Halting Fiber Formula ===")
    total_turnaround = 0
    total_era_halts = 0
    mismatches = 0
    d_cap = 4000
    for x0 in range(0, 600):
        for p in (0, 1):
            preds = predicted_era_halts_for_x0_p(x0, p, d_cap)
            d_min = (1 if x0 == 0 else max(1, 2 * x0 - 3)) if p == 1 else 2 * x0
            for d0 in range(d_min, d_cap + 1, 2):
                assert not is_cascade(x0, d0)
                total_turnaround += 1
                nxt, r_act = era_next_with_r(x0, d0)
                if nxt is None:
                    total_era_halts += 1
                    if preds.get(d0) != r_act:
                        print(f"MISMATCH: x0={x0}, d0={d0}, act={r_act}, pred={preds.get(d0)}")
                        mismatches += 1
                else:
                    if d0 in preds:
                        print(f"FALSE POSITIVE: x0={x0}, d0={d0}, pred_r={preds[d0]}, act={nxt}")
                        mismatches += 1
    print(f"Checked {total_turnaround:,} Turnaround states (x0 < 600, d0 <= {d_cap}):")
    print(f"  Total 1-era halting states found: {total_era_halts:,}")
    print(f"  Total mismatches (both directions!): {mismatches}")

    print("\n=== 2. Orbit Era Separation from Nearest Halting Fiber (First 1,500 Eras from evenStart) ===")
    x, d = 0, 7
    closest_records = []
    for era in range(1500):
        assert not is_cascade(x, d)
        p = d % 2
        best_gap = None
        if x >= 1:
            beta0 = 2 * x + 1 - 2 * p
            _, _, _, m0, _ = psi_and_stats(beta0)
            a0 = d + (1 + 3 * p) - 2 * x
            gap0 = a0 - (m0 - 1)
            best_gap = (abs(gap0) / max(1, d), gap0, 0, m0)
        r = 1
        while True:
            base, betar, always_ok = fiber_base_and_beta(x, p, r)
            assert always_ok
            _, _, _, mr, _ = psi_and_stats(betar)
            gap = d - base
            cand = (abs(gap) / max(1, d), gap, r, mr)
            if best_gap is None or cand[0] < best_gap[0]:
                best_gap = cand
            if base > d:
                break
            r += 1
        closest_records.append((best_gap[0], era, best_gap[1], best_gap[2], best_gap[3], p, x.bit_length(), d.bit_length()))
        nxt, r_exec = era_next_with_r(x, d)
        assert nxt is not None
        x, d = nxt

    closest_records.sort(key=lambda t: t[0])
    print("Top 12 closest approaches of the blank-tape era orbit to ANY 1-era halting fiber:")
    for rel, era, signed_diff, r_fib, mr, p, xbits, dbits in closest_records[:12]:
        print(
            f"  era={era:4d}: |d - Base|/d = {rel:.6e}, sign={'+' if signed_diff>=0 else '-'}, "
            f"r_fib={r_fib:2d}, minA={mr:4d}, p={p}, bits=({xbits},{dbits})"
        )


if __name__ == "__main__":
    main()
