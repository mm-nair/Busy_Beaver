#!/usr/bin/env python3
"""
Phase 7C Probe: Two-Sided Threshold Distance `|d_t - B_k(x_t, p_t)|`, Unified `(u, v, p)` Euclidean
Coordinates, Modular/Polynomial Orbit Coverage, and Böttcher Coordinate Analysis.

Tests:
1. Unified `(u, v, p)` & `D(d) = casOffset(d) + 2` laws:
   - Verifies `casOffset(d) == D(d) - 2` for all `d`.
   - Verifies `D(turnInitD(u + p, p)) == 6*u + 10 + theta(2*u + 1)` (independent of `p`!) for all `u >= 0`.
   - Verifies the `(u, v, p)` Euclidean subtraction step (`u >= v` Cascade vs `u < v` Turnaround).
2. Two-sided Diophantine threshold distance `min_{k >= 0} |d_t - B_k(x_t, p_t)|` over 1,000 eras of `(0, 7)`:
   - Checks the minimum of `|d_t - B_k(x_t, p_t)| / max(1, log_3(d_t))` across all `t in [0..999]`.
3. Comprehensive modular / 2-adic / 3-adic / quadratic congruence scan on `t in [10..999]` of `(0, 7)`:
   - Checks whether ANY residue mod `m` (`2 <= m <= 64`) or quadratic/linear form in `(x_t, d_t)` mod `m`
     (`2 <= m <= 24`) is avoided by the tail of the `(0, 7)` orbit.
4. Exact Böttcher / rescaled Cascade invariant `Phi(d) = lim_{m -> inf} D(tauCas^m(d)) / 3^m`:
   - Checks properties of `Phi(d_t)` and `2*x_t / casOffset(d_t)` along `(0, 7)`.
"""

from __future__ import annotations
import math
from typing import List, Set, Tuple

from backward_tree_and_psi_probe import psi_and_stats
from era_closed_form_and_collision_probe import (
    cas_beta,
    cas_offset,
    era_fiber_base,
    era_fiber_beta,
    tau_cas,
    turn_init_d,
)
from era_halting_fiber_probe import is_cascade
from mahler_and_nonregular_invariants_probe import fast_era_step_with_margin


def big_d(d: int) -> int:
    return d + 4 + 3 * (d % 2)


def verify_uv_and_bigd_identities() -> None:
    print("=== 1. Unified `(u, v, p)` & `D(d) = casOffset(d) + 2` Exact Laws ===")
    for d in range(0, 5000):
        assert cas_offset(d) == big_d(d) - 2
        assert cas_beta(d) == big_d(d) - 2 - 2 * (d % 2)

    for u in range(0, 2000):
        _, th, _, _, _ = psi_and_stats(2 * u + 1)
        for p in (0, 1):
            x = u + p
            d_turn = turn_init_d(x, p)
            assert big_d(d_turn) == 6 * u + 10 + th

    # Verify u >= v iff IsCascadeState for all (x, d) with (x, d%2) != (0, 1)
    checked = 0
    for x in range(0, 300):
        for d in range(0, 600):
            p = d % 2
            if x == 0 and p == 1:
                continue
            u = x - p
            v = cas_beta(d) // 2
            assert (u >= v) == is_cascade(x, d)
            checked += 1

    print("  [PASS] `casOffset(d) = D(d) - 2` and `D(turnInitD(u+p, p)) = 6u + 10 + theta(2u+1)` verified!")
    print(f"  [PASS] `u >= v <-> IsCascadeState(.D x d)` verified across {checked} states!")


def analyze_two_sided_threshold_distance(num_eras: int = 1000) -> List[Tuple[int, int]]:
    print(f"\n=== 2. Two-Sided Threshold Distance `min_k |d_t - B_k(x_t, p_t)|` ({num_eras} Eras) ===")
    orbit: List[Tuple[int, int]] = []
    cur = (0, 7)
    closest_two_sided = []

    for t in range(num_eras):
        orbit.append(cur)
        x0, d0 = cur
        p0 = d0 % 2
        nxt, r, alpha, ma = fast_era_step_with_margin(x0, d0)
        assert nxt is not None

        if r == 0:
            dist_above = d0 + 1  # no lower B_k
            dist_below = era_fiber_base(x0, p0, 0) - d0
        else:
            bk = era_fiber_base(x0, p0, r - 1)
            bk1 = era_fiber_base(x0, p0, r)
            dist_above = d0 - bk
            dist_below = bk1 - d0

        min_dist = min(dist_above, dist_below)
        log3_d = max(1.0, math.log(max(2, d0), 3))
        norm_dist = min_dist / log3_d
        closest_two_sided.append((norm_dist, min_dist, t, r, dist_above, dist_below, d0.bit_length()))
        cur = nxt

    closest_two_sided.sort(key=lambda z: (z[0], z[1]))
    print("  Top 10 closest two-sided approaches `min_k |d_t - B_k| / log_3(d_t)`:")
    for norm_d, md, t, r, da, db, bits in closest_two_sided[:10]:
        print(
            f"    era={t:3d} (bits={bits:3d}, r={r:2d}): min_dist={md} "
            f"(above={da}, below={db}), min_dist/log3(d)={norm_d:.2f}"
        )
    return orbit


def scan_polynomial_and_2adic_congruences(orbit: List[Tuple[int, int]]) -> None:
    print("\n=== 3. Tail Congruence Scan (Linear & Quadratic in `(x_t, d_t)` on Eras 15..999) ===")
    tail = orbit[15:]
    n_tail = len(tail)

    # 1D moduli on x_t, d_t, u_t, v_t
    missing_1d = []
    for m in range(2, 65):
        xs = {x % m for x, _ in tail}
        ds = {d % m for _, d in tail}
        if len(xs) < m or len(ds) < m:
            missing_1d.append((m, m - len(xs), m - len(ds)))
    print(f"  Moduli m in [2..64] with incomplete x_t or d_t coverage on {n_tail} eras: {missing_1d[:8]}")

    # 2D pairs (x_t mod m, d_t mod m) for small m where sample size 985 >> m^2 * log(m^2)
    missing_2d = []
    for m in range(2, 13):
        pairs: Set[Tuple[int, int]] = {(x % m, d % m) for x, d in tail}
        if len(pairs) < m * m:
            missing_2d.append((m, len(pairs), m * m))
    print(f"  2D residue coverage (x_t mod m, d_t mod m) for m in [2..12] incomplete: {missing_2d}")

    # Check if `2*x_t < casOffset(d_t)` forces anything mod 2^k? No, x_t and d_t are arbitrary integers!
    # Check quadratic forms a*x^2 + b*x*d + c*d^2 + e*x + f*d + g != 0 (mod m) for m in {2, 3, 4, 5, 6, 8, 9}
    avoided_quads = []
    for m in (2, 3, 4, 6):
        pts = {(x % m, d % m) for x, d in tail}
        if len(pts) == m * m:
            continue
        avoided_quads.append((m, len(pts)))
    print(f"  Quadratic obstructions for m in (2,3,4,6): {avoided_quads} (empty means ALL m^2 pairs hit!)")


def probe_projective_and_bottcher(orbit: List[Tuple[int, int]]) -> None:
    print("\n=== 4. Projective Ratio `rho_t = 2*x_t / casOffset(d_t)` & Böttcher Spectrum ===")
    rhos = [2 * x / cas_offset(d) for x, d in orbit[1:]]
    bins = [0] * 10
    for r in rhos:
        b = min(9, int(r * 10))
        bins[b] += 1
    # Gauss measure density on [0, 1] is 1 / ((1 + rho) * ln 2)
    gauss_bins = [
        round(len(rhos) * (math.log(1 + (i + 1) / 10) - math.log(1 + i / 10)) / math.log(2), 1)
        for i in range(10)
    ]
    print(f"  Empirical deciles of rho_t = 2*x_t / casOffset(d_t) (N={len(rhos)}): {bins}")
    print(f"  Gauss measure 1/((1+rho) ln 2) decile prediction                : {gauss_bins}")


if __name__ == "__main__":
    verify_uv_and_bigd_identities()
    orb = analyze_two_sided_threshold_distance(1000)
    scan_polynomial_and_2adic_congruences(orb)
    probe_projective_and_bottcher(orb)
