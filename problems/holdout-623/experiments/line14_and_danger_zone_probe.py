#!/usr/bin/env python3
"""
Phase 7B Probe 2:
1. Check `(0, 7)` up to 1,000 eras (`d ~ 10^160`, far past #429's 10^27 scale) using O(r log d)
   closed-form `fast_era_step_with_margin` — ensuring we don't miss an unexpected finite halt, and
   logging ALL close approaches (`alpha / max(1, minA) < 100`) across 1,000 eras!
2. Map the exact halting spectrum of the 1-parameter blank-left-tape family `(0, 2*k + 1)`
   (`evenNext -> (k, 14)`, where `k = 3` is Holdout #623 / #568!) for `0 <= k <= 5000` up to 25 eras:
   - Which `k` halt at Era 1, Era 2, ..., Era 25?
   - What is the exact structure of the halting `k`'s in `{-1, +1, +3}`-ternary and base 3?
3. Test Affine Ray (`AffRLE`) Obstruction:
   For any Turnaround affine ray `(a*t + x0, c*t + d0)` (`2*a < c`), check whether `H_1` or `H_2`
   intersects the ray!
"""

from __future__ import annotations
from collections import Counter
import time
from typing import List, Tuple

from mahler_and_nonregular_invariants_probe import fast_era_step_with_margin


def check_orbit_1000_eras() -> None:
    t0 = time.time()
    cur = (0, 7)
    close_hits = []
    underflows = []
    r_hist = Counter()
    for era in range(1000):
        nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
        if nxt is None:
            print(f"!!! BREAKTHROUGH: (0, 7) HALTS AT ERA {era} !!! state={cur}")
            return
        r_hist[r] += 1
        if alpha < ma:
            underflows.append((era, r, alpha, ma))
        if alpha < 100 * max(1, ma):
            close_hits.append((era, cur[1].bit_length(), r, alpha, ma))
        cur = nxt
    dt = time.time() - t0
    print(
        f"=== 1. 1,000-Era Closed-Form Check of (0, 7) ({dt:.2f}s) ===\n"
        f"  d_1000 has {cur[1].bit_length()} bits (~10^{int(cur[1].bit_length()*0.30103)})\n"
        f"  Underflows in 1,000 eras: {underflows}\n"
        f"  All eras with alpha < 100 * max(1, minA): {close_hits}\n"
        f"  Cascade count r distribution (top 8): {r_hist.most_common(8)}"
    )


def scan_blank_left_family(max_k: int = 5000, max_eras: int = 25) -> None:
    print(f"\n=== 2. Halting Spectrum of `(0, 2*k + 1)` (`k = 0..{max_k}`, `k=3` is #623) ===")
    halt_by_era = Counter()
    halting_ks: List[Tuple[int, int]] = []
    for k in range(max_k + 1):
        cur = (0, 2 * k + 1)
        halted_era = None
        for t in range(1, max_eras + 1):
            nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
            if nxt is None:
                halted_era = t
                break
            cur = nxt
        if halted_era is not None:
            halt_by_era[halted_era] += 1
            halting_ks.append((k, halted_era))

    print(f"  Total k in [0..{max_k}] halting within {max_eras} eras: {len(halting_ks)} ({100*len(halting_ks)/(max_k+1):.3f}%)")
    print(f"  Halting era distribution: {dict(sorted(halt_by_era.items()))}")
    print(f"  First 25 halting (k, era): {halting_ks[:25]}")
    deep_ks = [(k, e) for k, e in halting_ks if e >= 10]
    print(f"  Deep halting (k, era >= 10): {deep_ks}")


def test_affine_ray_hits() -> None:
    print("\n=== 3. Affine Ray (`AffRLE`) Intersection Test `(a*t + x0, c*t + d0)` ===")
    rays_tested = 0
    rays_hit_h1 = 0
    rays_hit_h_le_5 = 0
    for a in range(1, 7):
        for c in range(2 * a + 1, 2 * a + 12):
            for x0 in range(0, 6):
                for d0 in range(2 * x0 + 3, 2 * x0 + 9):
                    rays_tested += 1
                    hit1 = False
                    hit5 = False
                    for t in range(0, 1500):
                        cur = (a * t + x0, c * t + d0)
                        nxt, _, _, _ = fast_era_step_with_margin(cur[0], cur[1])
                        if nxt is None:
                            hit1 = True
                            hit5 = True
                            break
                        if not hit5 and t < 300:
                            c2 = nxt
                            for _ in range(4):
                                n2, _, _, _ = fast_era_step_with_margin(c2[0], c2[1])
                                if n2 is None:
                                    hit5 = True
                                    break
                                c2 = n2
                    if hit1:
                        rays_hit_h1 += 1
                    if hit5:
                        rays_hit_h_le_5 += 1
    print(
        f"  Tested {rays_tested} affine Turnaround rays: "
        f"hit H_1 within t<1500: {rays_hit_h1}/{rays_tested}, "
        f"hit H_<=5: {rays_hit_h_le_5}/{rays_tested}"
    )


if __name__ == "__main__":
    check_orbit_1000_eras()
    scan_blank_left_family(max_k=5000, max_eras=25)
    test_affine_ray_hits()
