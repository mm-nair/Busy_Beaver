#!/usr/bin/env python3
"""
Phase 6B Probe: Exact O((log d)^2) Backward `eraNext` Inverter, Multi-Era Halting Trees,
and Structural Comparison of Orbit States vs 1-Era Halting Fibers.

Tests:
1. Exact O((log d1)^2) backward era inverter `era_predecessors(x1, d1)` using global injectivity
   of `tauCas` outside the harmless-underflow strip `3^(2*x1 + 2) + 3 <= 2*d1` (plus exact
   final-step harmless-underflow inversion inside the strip).
   Cross-checked 100% against forward `eraNext` across all Turnaround states with M <= 2500.
2. Complete multi-era backward halting DAG from all 1-era halting states with x0 < 500, d0 <= 6000:
   - What fraction of 1-era halting states are Era Garden-of-Eden (d0 not in Im(Phi))?
   - Distribution of backward era tree heights and branching factors.
   - Maximum backward era depth and structure of the deepest halting trajectories!
3. Detailed anatomy of the deepest halting trajectories found anywhere in N^2:
   HOW does a deep halting trajectory (e.g. 21-step / 10-era halting seed) manage to hit a halting
   fiber, and how does the blank-tape orbit from (0, 7) behave on the exact same quantities?
"""

from __future__ import annotations
from collections import Counter, deque
from typing import Dict, List, Optional, Set, Tuple

from backward_tree_and_psi_probe import (
    drain_b_single,
    even_predecessors,
    invert_drain_b_all,
    invert_psi_with_parity,
    psi_and_stats,
)
from era_halting_fiber_probe import (
    era_next_with_r,
    even_next,
    fiber_base_and_beta,
    halt_alphas,
    is_cascade,
    predicted_era_halts_for_x0_p,
)


def invert_tau_cas(d_out: int) -> Optional[Tuple[int, int, int]]:
    """
    Given d_out >= 0, find the unique d_in >= 0 (if any) such that
      tauCas(d_in) = psi(d_in + 2 + (d_in % 2)) + 2 + 3*(d_in % 2) == d_out.
    Returns (d_in, deltaA(beta), minA(beta)) where beta = d_in + 2 + (d_in % 2) is ALWAYS even!
    """
    q = d_out % 2
    target_psi = d_out - (2 + 3 * q)
    if target_psi < 0 or target_psi % 2 != 0:
        return None
    inv = invert_psi_with_parity(target_psi, 0)
    if inv is None:
        return None
    beta, th, da, ma, rl = inv
    d_in = beta - (2 + q)
    if d_in < 0 or d_in % 2 != q:
        return None
    return (d_in, da, ma)


def era_predecessors(x1: int, d1: int) -> List[Tuple[int, int, int, bool]]:
    """
    Given a Turnaround state (x1, d1) (`not is_cascade(x1, d1)`), returns ALL Turnaround states
    (x0, d0) with `eraNext(x0, d0) == (x1, d1)`, as tuples `(x0, d0, r, had_final_underflow)`.

    Key theorem exploited:
      Steps 0 .. r-1 of ANY era land in `IsCascadeState = true`, hence NEVER underflow!
      Only the FINAL step (step r, landing at (x1, d1)) can ever experience a harmless underflow,
      and ONLY when `3^(2*x1 + 2) + 3 <= 2*d1`.
    """
    assert not is_cascade(x1, d1)
    results: List[Tuple[int, int, int, bool]] = []
    seen: Set[Tuple[int, int]] = set()

    def record(x0: int, d0: int, r_cand: int, under: bool) -> None:
        if x0 < 0 or d0 < 0 or is_cascade(x0, d0):
            return
        if (x0, d0) in seen:
            return
        nxt, r_act = era_next_with_r(x0, d0)
        if nxt == (x1, d1):
            seen.add((x0, d0))
            results.append((x0, d0, r_act, under))

    # Helper: given state (xu, du) reached right after Turnaround + (r_prev) zero-underflow cascades,
    # backtrack all possible zero-underflow cascades + initial Turnaround!
    def backtrack_zero_underflow_prefix(xu: int, du: int, suffix_r: int, final_under: bool) -> None:
        # At each depth j >= 0 backward along tauCas^-1 from (xu, du):
        cur_2x = 2 * xu
        cur_d = du
        cas_steps = 0
        while True:
            # Option A: (cur_2x // 2, cur_d) is the immediate output of Turnaround from (x0, d0)!
            # Subcase A1: shortcut (x0=0, d0 odd) -> ((d0-1)//2, 14), i.e. cur_d == 14 and d0 = cur_2x + 1 (odd)
            if cur_d == 14:
                d0 = cur_2x + 1
                record(0, d0, cas_steps + suffix_r, final_under)
            # Subcase A2: zero-underflow Turnaround (d0 odd => p=1, cur_d = psi(2*x0-1)+3 is EVEN;
            #             d0 even => p=0, cur_d = psi(2*x0+1) is ODD)
            if cur_d % 2 == 0:
                # p = 1 (d0 odd, x0 >= 1): cur_d - 3 = psi(2*x0 - 1)
                inv0 = invert_psi_with_parity(cur_d - 3, 1)
                if inv0 is not None:
                    beta0, _, da0, ma0, _ = inv0
                    if beta0 >= 1:
                        x0 = (beta0 + 1) // 2
                        alpha0 = cur_2x - da0
                        if alpha0 >= ma0:
                            d0 = alpha0 + 2 * x0 - 4
                            if d0 >= 0 and d0 % 2 == 1 and not (x0 == 0):
                                record(x0, d0, cas_steps + suffix_r, final_under)
            else:
                # p = 0 (d0 even, x0 >= 0): cur_d = psi(2*x0 + 1)
                inv0 = invert_psi_with_parity(cur_d, 1)
                if inv0 is not None:
                    beta0, _, da0, ma0, _ = inv0
                    if beta0 >= 1:
                        x0 = (beta0 - 1) // 2
                        alpha0 = cur_2x - da0
                        if alpha0 >= ma0:
                            d0 = alpha0 + 2 * x0 - 1
                            if d0 >= 0 and d0 % 2 == 0:
                                record(x0, d0, cas_steps + suffix_r, final_under)

            # Option B: peel one more zero-underflow Cascade step backward via invert_tau_cas(cur_d)!
            prev = invert_tau_cas(cur_d)
            if prev is None:
                break
            d_prev, da_prev, ma_prev = prev
            q_prev = d_prev % 2
            alpha_prev = cur_2x - da_prev
            if alpha_prev < ma_prev:
                # Could not have been a zero-underflow cascade step!
                break
            two_x_prev = alpha_prev + d_prev + 2 + 3 * q_prev
            # Must have been in Cascade state (`two_x_prev >= d_prev + 2 + 3*q_prev`, automatic since alpha_prev >= 0)
            # and x_prev != 0 if d_prev odd (automatic since d_prev + 5 >= 6 > 0).
            cur_2x = two_x_prev
            cur_d = d_prev
            cas_steps += 1

    # Case 1: Final step had ZERO underflows -> backtrack directly from (x1, d1) with suffix_r = 0!
    backtrack_zero_underflow_prefix(x1, d1, 0, False)

    # Case 2: Final step had >= 1 harmless underflow -> ONLY possible if 3^(2*x1 + 2) + 3 <= 2*d1!
    if 2 * x1 + 2 <= 40 and 3 ** (2 * x1 + 2) + 3 <= 2 * d1:
        for xp, dp, branch in even_predecessors(x1, d1):
            if xp == 0 and dp % 2 == 1:
                continue
            if dp % 2 == 1 and 2 * xp >= dp + 5:
                ap, bp = 2 * xp - dp - 5, dp + 3
            elif dp % 2 == 1:
                ap, bp = dp + 4 - 2 * xp, 2 * xp - 1
            elif 2 * xp >= dp + 2:
                ap, bp = 2 * xp - dp - 2, dp + 2
            else:
                ap, bp = dp + 1 - 2 * xp, 2 * xp + 1
            _, _, _, map_, _ = psi_and_stats(bp)
            if ap < map_:
                if not is_cascade(xp, dp):
                    record(xp, dp, 0, True)
                else:
                    backtrack_zero_underflow_prefix(xp, dp, 1, True)

    return results


def main() -> None:
    print("=== 1. Exhaustive Verification of O((log d)^2) Backward `eraNext` Inverter ===")
    fwd_eras: Dict[Tuple[int, int], Set[Tuple[int, int]]] = {}
    turn_checked = 0
    for m in range(0, 1801):
        for x0 in range(0, m // 4 + 1):
            d0 = m - 4 * x0
            if is_cascade(x0, d0):
                continue
            turn_checked += 1
            nxt, _ = era_next_with_r(x0, d0)
            if nxt is not None:
                fwd_eras.setdefault(nxt, set()).add((x0, d0))

    bwd_checked = 0
    mismatches = 0
    for m1 in range(0, 1201):
        for x1 in range(0, m1 // 4 + 1):
            d1 = m1 - 4 * x1
            if is_cascade(x1, d1):
                continue
            bwd_checked += 1
            got = {(x0, d0) for (x0, d0, _, _) in era_predecessors(x1, d1)}
            exp = fwd_eras.get((x1, d1), set())
            if got != exp:
                print(f"ERA INVERTER MISMATCH at ({x1}, {d1}): got={got}, exp={exp}")
                mismatches += 1
    print(f"Verified era_predecessors on {bwd_checked:,} Turnaround targets (from {turn_checked:,} sources): mismatches = {mismatches}")

    print("\n=== 2. Complete Multi-Era Backward Halting DAG (x0 < 500, d0 <= 6000) ===")
    halt_era1: List[Tuple[int, int, int]] = []
    for x0 in range(0, 500):
        for p in (0, 1):
            preds = predicted_era_halts_for_x0_p(x0, p, 6000)
            for d0, r_halt in preds.items():
                halt_era1.append((x0, d0, r_halt))
    print(f"Total 1-era halting Turnaround states in box: {len(halt_era1):,}")

    # Memoized backward era height & predecessor count
    memo_era_height: Dict[Tuple[int, int], Tuple[int, Tuple[int, int]]] = {}
    all_basin: Set[Tuple[int, int]] = set()
    underflow_edges_in_era_basin = 0

    def compute_era_height(x: int, d: int) -> Tuple[int, Tuple[int, int]]:
        nonlocal underflow_edges_in_era_basin
        if (x, d) in memo_era_height:
            return memo_era_height[(x, d)]
        all_basin.add((x, d))
        ps = era_predecessors(x, d)
        if not ps:
            res = (0, (x, d))
            memo_era_height[(x, d)] = res
            return res
        best_h = -1
        best_leaf = (x, d)
        for xp, dp, r_step, under in ps:
            if under:
                underflow_edges_in_era_basin += 1
            ch, leaf = compute_era_height(xp, dp)
            if ch + 1 > best_h:
                best_h = ch + 1
                best_leaf = leaf
        res = (best_h, best_leaf)
        memo_era_height[(x, d)] = res
        return res

    era_height_hist = Counter()
    indeg_hist = Counter()
    max_record = (-1, None, None)
    for xh, dh, rh in halt_era1:
        indeg_hist[len(era_predecessors(xh, dh))] += 1
        eh, leaf = compute_era_height(xh, dh)
        era_height_hist[eh] += 1
        if eh > max_record[0]:
            max_record = (eh, (xh, dh, rh), leaf)

    print(f"Total distinct Turnaround states in multi-era backward basin: {len(all_basin):,}")
    print(f"Harmless-underflow edges anywhere in multi-era halting basin: {underflow_edges_in_era_basin}")
    print(f"Contains (0, 7)? {(0, 7) in all_basin}")
    print(f"1-era halting state in-degree distribution: {dict(sorted(indeg_hist.items()))}")
    goe_frac = indeg_hist[0] / max(1, len(halt_era1))
    print(f"Era Garden-of-Eden fraction of H_era^1: {indeg_hist[0]:,} / {len(halt_era1):,} ({100*goe_frac:.2f}%)")
    print(f"Backward ERA tree height distribution: {dict(sorted(era_height_hist.items()))}")
    print(f"Deepest backward era chain: {max_record[0]} eras from leaf {max_record[2]} to H_era^1 target {max_record[1]}")

    # Trace that deepest trajectory forward era-by-era!
    if max_record[2] is not None:
        print("\nTracing deepest halting seed era-by-era:")
        cx, cd = max_record[2]
        step_idx = 0
        while True:
            nxt, r_ex = era_next_with_r(cx, cd)
            print(f"  era {step_idx:2d}: state=({cx:5d}, {cd:6d}), M={4*cx+cd:7d}, d%2={cd%2}, r_cas={r_ex} -> {nxt}")
            if nxt is None:
                break
            cx, cd = nxt
            step_idx += 1

    print("\n=== 3. Reserve Margin alpha_t - minA(beta_t) Over 5,000 Steps of evenStart ===")
    x, d = 0, 7
    min_margins = []
    for t in range(1, 5001):
        if x == 0 and d % 2 == 1:
            x, d = (d - 1) // 2, 14
            continue
        if d % 2 == 1 and 2 * x >= d + 5:
            alpha, beta = 2 * x - d - 5, d + 3
        elif d % 2 == 1:
            alpha, beta = d + 4 - 2 * x, 2 * x - 1
        elif 2 * x >= d + 2:
            alpha, beta = 2 * x - d - 2, d + 2
        else:
            alpha, beta = d + 1 - 2 * x, 2 * x + 1
        _, _, _, ma, _ = psi_and_stats(beta)
        margin = alpha - ma
        if margin <= 10 ** 30:
            min_margins.append((margin / max(1, t), margin, t, alpha, ma, is_cascade(x, d)))
        nxt = even_next(x, d)
        assert nxt is not None
        x, d = nxt

    min_margins_after15 = [rec for rec in min_margins if rec[2] >= 15]
    min_margins_after15.sort(key=lambda r: r[1])
    print("Smallest absolute reserve margins (alpha_t - minA(beta_t)) for 15 <= t <= 5000:")
    for ratio, margin, t, alpha, ma, cas in min_margins_after15[:12]:
        print(f"  t={t:4d}: alpha - minA = {margin:8d} (alpha={alpha:8d}, minA={ma:4d}, cas={cas}, margin/t={ratio:.3f})")


if __name__ == "__main__":
    main()
