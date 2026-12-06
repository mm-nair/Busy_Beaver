#!/usr/bin/env python3
"""
Phase 7B Probe 3: Exact Diagonalized `d_tilde` Coordinates, Unified `turnGap` Dynamics,
and Symbolic Itinerary Cylinder Analysis.

Tests:
1. Exact affine-diagonalized coordinate `d_tilde(d) = d + 4 + 3*(d % 2)`:
   - Verifies `d_tilde(tauCas(d)) == 3 * d_tilde(d) + theta(casBeta(d))` for all `d >= 0`.
   - Verifies the fraction-free `{-1, +1, +3}` digit-count expansion of `eraFiberBase(x0, p0, r)`
     for all `x0 >= 1, p0 in {0, 1}, r >= 0`:
       `B_r(x0, p0) = (3^(r+2) - 1)*x0 + (5 - 3*p0)*3^(r+1) - 2*r - 8`
       `              + sum_{i=-1}^{r-1} [3^(r-i)*N_{-1}(beta_i) + (2*3^(r-i)-1)*N_{+1}(beta_i) - N_{+3}(beta_i)]`
2. Unified `turnGap(x, d) = casOffset(d) - 2*x` laws:
   - `turnGap(x_{t+1}, d_{t+1}) == eraFiberBase(x_t, p_t, r_t) - d_t` across all zero-underflow eras.
   - Universal parity alternation `d_{t+1} % 2 == 1 - (d_t % 2)` across all zero-underflow eras,
     vs exact parity-flip count modulo 2 during harmless underflows!
3. Symbolic Dynamics Itinerary Cylinders & `turnGap` Distribution:
   - Compares symbolic itineraries `(r_0, r_1, ...)` and normalized `turnGap / d` on `(0, 7)`
     vs halting seeds `(0, 2*k + 1)` (`k = 4, 8, 36, 42, 125, 172, 585`).
"""

from __future__ import annotations
from typing import List, Tuple

from backward_tree_and_psi_probe import psi_and_stats
from era_closed_form_and_collision_probe import (
    canonical_pm13_digits,
    cas_beta,
    cas_offset,
    era_fiber_base,
    era_fiber_beta,
    tau_cas,
    tau_cas_iter,
    turn_init_d,
)
from era_halting_fiber_probe import drain_b_single, era_next_with_r, is_cascade
from mahler_and_nonregular_invariants_probe import fast_era_step_with_margin


def d_tilde(d: int) -> int:
    return d + 4 + 3 * (d % 2)


def turn_gap(x: int, d: int) -> int:
    return cas_offset(d) - 2 * x


def pm13_weighted_term(b: int, m: int) -> int:
    digs = canonical_pm13_digits(b)
    nm1 = digs.count(-1)
    np1 = digs.count(1)
    np3 = digs.count(3)
    return (3**m) * nm1 + (2 * (3**m) - 1) * np1 - np3


def test_diagonalized_and_fraction_free_laws() -> None:
    print("=== 1. Exact Diagonalized `d_tilde` & Fraction-Free `eraFiberBase` Expansion ===")
    for d in range(0, 5000):
        _, th, _, _, _ = psi_and_stats(cas_beta(d))
        assert d_tilde(tau_cas(d)) == 3 * d_tilde(d) + th

    checked = 0
    for x0 in range(1, 150):
        for p0 in (0, 1):
            beta_m1 = (2 * x0 - 1) if p0 == 1 else (2 * x0 + 1)
            for r in range(0, 6):
                lhs = era_fiber_base(x0, p0, r)
                poly_exp = (3 ** (r + 2) - 1) * x0 + (5 - 3 * p0) * (3 ** (r + 1)) - 2 * r - 8
                digit_sum = pm13_weighted_term(beta_m1, r + 1)
                for i in range(0, r):
                    beta_i = era_fiber_beta(x0, p0, i)
                    digit_sum += pm13_weighted_term(beta_i, r - i)
                rhs = poly_exp + digit_sum
                assert lhs == rhs, f"Mismatch at {(x0, p0, r)}: {lhs} != {rhs}"
                checked += 1

    # Also check x0 = 0, p0 = 1 shortcut formula!
    for r in range(0, 8):
        lhs = era_fiber_base(0, 1, r)
        rhs = 9 * (3 ** (r + 1) - 1) - 2 * r - 1 + sum(
            pm13_weighted_term(era_fiber_beta(0, 1, i), r - i) for i in range(0, r)
        )
        assert lhs == rhs, f"Shortcut mismatch at r={r}: {lhs} != {rhs}"

    print(f"  [PASS] `d_tilde(tauCas(d)) = 3*d_tilde(d) + theta` verified for 5,000 d's!")
    print(f"  [PASS] Exact fraction-free `{-1,+1,+3}` polynomial-exponential `eraFiberBase` verified on {checked + 8} cases!")


def count_underflow_resets_in_drainb(a: int, b: int, d: int) -> Tuple[int, int]:
    """Counts exact number of (a == 0 and r == 1) harmless-underflow resets inside drainBSingle."""
    resets = 0
    while b > 0:
        j, r = divmod(b - 1, 3)
        if r == 0:
            assert a > 0
            a -= 1
            b = j
            d += 6 * j + 7
        elif r == 1:
            if a == 0:
                resets += 1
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
    return d, resets


def test_turngap_and_underflow_parity_law() -> None:
    print("\n=== 2. Unified `turnGap` Law & Exact Underflow Parity-Flip Theorem ===")
    # Test drainB parity law: d' % 2 == (d + b + resets) % 2 across all surviving (a, b, d)
    tested_dr = 0
    for a in range(0, 6):
        for b in range(0, 400):
            res = drain_b_single(a, b, 0)
            if res is not None:
                _, d_out = res
                d_chk, resets = count_underflow_resets_in_drainb(a, b, 0)
                assert d_out == d_chk
                assert d_out % 2 == (b + resets) % 2
                tested_dr += 1
    print(f"  [PASS] Exact `drainB` parity law `d' ≡ d + b + #resets (mod 2)` verified on {tested_dr} pairs!")

    # Verify turnGap(x1, d1) == eraFiberBase(x0, p0, r) - d0 and parity flip on 200,000 states
    tested_era = 0
    for M in range(0, 1501):
        for x0 in range(0, M // 4 + 1):
            d0 = M - 4 * x0
            if is_cascade(x0, d0):
                continue
            nxt, r, alpha, ma = fast_era_step_with_margin(x0, d0)
            if nxt is not None and alpha >= ma:
                x1, d1 = nxt
                assert d1 % 2 == 1 - (d0 % 2)
                assert turn_gap(x1, d1) == era_fiber_base(x0, d0 % 2, r) - d0
                tested_era += 1
    print(f"  [PASS] `turnGap(x1, d1) == B_r - d0` & `d1 % 2 == 1 - d0 % 2` verified on {tested_era} eras!")


def compare_itineraries_on_line14() -> None:
    print("\n=== 3. Symbolic Itineraries `(r_0, r_1, ...)` on `(0, 2*k + 1)` Near `k = 3` (#623) ===")
    interesting_ks = [0, 1, 2, 3, 4, 5, 6, 7, 8, 125, 172, 585]
    for k in interesting_ks:
        cur = (0, 2 * k + 1)
        itin: List[int] = []
        status = "SURVIVES 25+"
        for t in range(1, 26):
            nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
            itin.append(r)
            if nxt is None:
                status = f"HALTS at Era {t} (r={r}, alpha={alpha}<minA={ma})"
                break
            cur = nxt
        tag = "  <-- HOLDOUT #623/#568" if k == 3 else ""
        print(f"  k={k:3d} (d0={2*k+1:4d}): {status:34s} itin={itin[:18]}{tag}")


if __name__ == "__main__":
    test_diagonalized_and_fraction_free_laws()
    test_turngap_and_underflow_parity_law()
    compare_itineraries_on_line14()
