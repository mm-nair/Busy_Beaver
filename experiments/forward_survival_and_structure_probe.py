#!/usr/bin/env python3
"""
Phase 7B Forward Survival & Deep Halting Trajectory Anatomy Probe:

Scans ALL Turnaround seeds `(x0, d0)` with initial mass `M0 = 4*x0 + d0 <= 800` forward for up to
30 eras (where `d_t` reaches ~10^15..10^25), recording:
1. Exact distribution of halting era `T` (1-indexed: T=1 means `eraNext(s0) == None`, T=2 means
   `eraNext(eraNext(s0)) == None`, etc.).
2. Any harmless underflows encountered along surviving vs halting trajectories.
3. Full trajectory anatomy of the deepest halting seeds `(x0, d0)` — inspecting how an orbit
   survives 8..15+ eras of exponential growth and then hits a tiny `minA` halting window!
"""

from __future__ import annotations
from collections import Counter
from typing import List, Optional, Tuple

from era_halting_fiber_probe import is_cascade
from mahler_and_nonregular_invariants_probe import fast_era_step_with_margin


def scan_forward_survival(max_M0: int = 800, max_eras: int = 25) -> None:
    print(f"=== Scanning ALL Turnaround seeds with M0 <= {max_M0} for {max_eras} forward eras ===")
    total_seeds = 0
    halt_era_hist = Counter()
    surviving_count = 0
    deepest_halts: List[Tuple[int, Tuple[int, int], List[Tuple[int, int, int, int, int]]]] = []
    underflow_then_halt = 0
    underflow_survive = 0

    for M0 in range(0, max_M0 + 1):
        for x0 in range(0, M0 // 4 + 1):
            d0 = M0 - 4 * x0
            if is_cascade(x0, d0):
                continue
            total_seeds += 1
            cur = (x0, d0)
            had_underflow = False
            trace: List[Tuple[int, int, int, int, int]] = []
            halted_at: Optional[int] = None

            for t in range(1, max_eras + 1):
                nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
                trace.append((cur[0], cur[1], r, alpha, ma))
                if nxt is None:
                    halted_at = t
                    break
                if alpha < ma:
                    had_underflow = True
                cur = nxt

            if halted_at is not None:
                halt_era_hist[halted_at] += 1
                if had_underflow:
                    underflow_then_halt += 1
                if len(deepest_halts) < 5 or halted_at >= deepest_halts[-1][0]:
                    deepest_halts.append((halted_at, (x0, d0), trace))
                    deepest_halts.sort(key=lambda item: -item[0])
                    deepest_halts = deepest_halts[:8]
            else:
                surviving_count += 1
                if had_underflow:
                    underflow_survive += 1

    total_halted = sum(halt_era_hist.values())
    print(f"  Total Turnaround seeds (M0 <= {max_M0}): {total_seeds}")
    print(f"  Halted within {max_eras} eras: {total_halted} ({100*total_halted/total_seeds:.3f}%)")
    print(f"  Survived {max_eras} eras:      {surviving_count} ({100*surviving_count/total_seeds:.3f}%)")
    print(f"  Harmless underflow -> later halt: {underflow_then_halt}; -> survive: {underflow_survive}")
    print(f"  Halting era T distribution: {dict(sorted(halt_era_hist.items()))}")

    print("\n=== Top Deepest-Halting Seeds Found in M0 <= 800 ===")
    for T, seed, tr in deepest_halts[:5]:
        print(f"  Seed {seed} (M0={4*seed[0]+seed[1]}) HALTS at Era T={T}:")
        for idx, (cx, cd, cr, calpha, cma) in enumerate(tr, 1):
            print(
                f"    era {idx:2d}: x={cx}, d={cd} (bits={cd.bit_length():2d}), "
                f"r={cr}, alpha={calpha}, minA={cma}, margin={calpha - cma}"
            )


if __name__ == "__main__":
    scan_forward_survival(max_M0=800, max_eras=25)
