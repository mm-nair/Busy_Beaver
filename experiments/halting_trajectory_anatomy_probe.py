#!/usr/bin/env python3
"""
Phase 7D Probe: Anatomy of Deep Halting Trajectories (`k = 125, 172, 585`), Extended Spectrum
on `(0, 2*k + 1)` across Eras 1..120, and Exact Poincaré-Gauss Invariant Density Verification.

Goals:
1. Verify the exact newly proved Perron-Frobenius invariant density
   `f(rho) = 1 / ((1 + rho) * (1 + 2 * rho) * ln(3/2))` against the empirical deciles of
   `rho_t = 2 * x_t / casOffset(d_t)` on `(0, 7)`.
2. Inspect the full era-by-era anatomy of `k = 125` (halts Era 13), `k = 172` (halts Era 18),
   and `k = 585` (halts Era 14) on `(0, 2*k + 1)`:
   - Do they experience earlier harmless underflows, or run purely in the zero-underflow sector
     for 17 eras up to `d ~ 10^10` before hitting a tiny gap `B_r - d_t = 4`?
3. Check `(0, 2*k + 1)` for `k = 0..5000` from Era 25 out to Era 120: do ANY trajectories halt
   after Era 25, and how does the empirical survival curve decay with `d_t`?
4. Test candidate non-regular / tree / subword / Ostrowski / 2-adic-3-adic separation properties
   comparing `(0, 7)` against all deep-halting trajectories!
"""

from __future__ import annotations
import math
from typing import List, Tuple

from era_closed_form_and_collision_probe import cas_offset, era_fiber_base
from mahler_and_nonregular_invariants_probe import fast_era_step_with_margin


def verify_poincare_gauss_density() -> None:
    print("=== 1. Exact Poincaré-Gauss Density `1 / ((1+rho)(1+2*rho) ln(3/2))` vs Orbit ===")
    cur = (0, 7)
    rhos = []
    for t in range(1000):
        if t >= 1:
            rhos.append(2 * cur[0] / cas_offset(cur[1]))
        nxt, _, _, _ = fast_era_step_with_margin(cur[0], cur[1])
        assert nxt is not None
        cur = nxt

    emp = [0] * 10
    for r in rhos:
        emp[min(9, int(r * 10))] += 1

    # Exact integral of (2/(1+2*rho) - 1/(1+rho)) / ln(3/2) on [a, b] is
    # [ln((1+2b)/(1+b)) - ln((1+2a)/(1+a))] / ln(3/2)
    theo = []
    norm = math.log(1.5)
    for i in range(10):
        a = i / 10.0
        b = (i + 1) / 10.0
        mass = (math.log((1 + 2 * b) / (1 + b)) - math.log((1 + 2 * a) / (1 + a))) / norm
        theo.append(round(len(rhos) * mass, 1))

    print(f"  Empirical deciles (N={len(rhos)})                  : {emp}")
    print(f"  Exact proved PF density `1/((1+r)(1+2r)ln(3/2))`: {theo}")


def inspect_deep_halters() -> None:
    print("\n=== 2. Era-by-Era Anatomy of Deep Halters `k = 125, 172, 585` on `(0, 2k+1)` ===")
    for k in (125, 172, 585):
        print(f"  --- Seed k={k} -> .D 0 {2*k+1} ---")
        cur = (0, 2 * k + 1)
        t = 0
        while True:
            nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
            p0 = cur[1] % 2
            ceil_gap = era_fiber_base(cur[0], p0, r) - cur[1]
            uf_tag = " [UNDERFLOW!]" if alpha < ma else ""
            if nxt is None:
                print(
                    f"    era={t:2d}: x={cur[0]}, d={cur[1]} ({cur[1].bit_length()}b) "
                    f"r={r}, alpha={alpha} < minA={ma} --> HALT!"
                )
                break
            if t >= 10 or alpha < ma or ceil_gap <= 20:
                print(
                    f"    era={t:2d}: x={cur[0]}, d={cur[1]} ({cur[1].bit_length()}b) "
                    f"r={r}, alpha={alpha}, minA={ma}, B_r-d={ceil_gap}{uf_tag}"
                )
            cur = nxt
            t += 1


def scan_extended_eras_line14(max_k: int = 5000, max_eras: int = 100) -> None:
    print(f"\n=== 3. Extended Survival Check on `(0, 2k+1)` (`k=0..{max_k}`, up to {max_eras} Eras) ===")
    late_halts: List[Tuple[int, int, int]] = []
    underflow_survivors: List[Tuple[int, int, int, int]] = []
    for k in range(max_k + 1):
        cur = (0, 2 * k + 1)
        for t in range(1, max_eras + 1):
            nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
            if nxt is None:
                if t > 20:
                    late_halts.append((k, t, cur[1].bit_length()))
                break
            if alpha < ma and t >= 5:
                underflow_survivors.append((k, t, alpha, ma))
            cur = nxt
    print(f"  Halts occurring AFTER Era 20 (up to Era {max_eras}) in k=0..{max_k}: {late_halts}")
    print(f"  Harmless underflows at Era >= 5 that SURVIVED: {underflow_survivors[:15]} (total {len(underflow_survivors)})")


if __name__ == "__main__":
    verify_poincare_gauss_density()
    inspect_deep_halters()
    scan_extended_eras_line14(5000, 80)
