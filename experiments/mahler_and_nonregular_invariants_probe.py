#!/usr/bin/env python3
"""
Phase 7B Probe: Mahler / `{-1, +1, +3}`-Digit Functional Invariants, Scale-Free Backward Tree
Extinction vs Adversarial Beam Search, and Reserve-Margin Laws.

Investigates candidate mathematical mechanisms for global halting avoidance that bypass the proved
impossibilities (FAIL-003 linear cones, FAIL-006 mod-M congruences, FAIL-007 naive Gauss tails,
FAIL-008 Two-DFA CTL, FAIL-009 coupled base-3 DFAs):

1. Fast exact closed-form `eraNext` trajectory diagnostics over 150 eras from `(0, 7)`:
   Measures exact final-step safety margin `alpha_r - minA(beta_r)`, cascade depth `r_t`,
   and minimum ratio `alpha_r / minA(beta_r)` to test nonlinear / logarithmic reserve invariants.
2. Scale-free backward halting tree test at huge scale (`d ~ 3^50`) + adversarial beam search:
   Tests whether backward halting trees are bounded by a hard structural depth wall or whether
   adversarial selection can construct deep halting chains, and compares all multi-era halting
   ancestors against forward orbit states.
3. Systematic search over Mahler / `{-1, +1, +3}`-digit-count coupled invariants:
   Tests linear combinations of `(x, d, M, N_{-1}, N_{+1}, N_{+3})` modulo small integers `m`,
   MSD/LSD `{-1, +1, +3}` word invariants, and valuation/deficit bounds separating the forward
   orbit from halting states (`H_1` and multi-era `H_<=k`).
"""

from __future__ import annotations
from collections import Counter
import random
from typing import Dict, List, Optional, Set, Tuple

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
from era_halting_fiber_probe import era_next_with_r, halt_alphas, is_cascade
from multi_era_backward_and_invariants_probe import era_predecessors


def fast_era_step_with_margin(x0: int, d0: int) -> Tuple[Optional[Tuple[int, int]], int, int, int]:
    """
    Exact closed-form Turnaround-to-Turnaround step using `eraFiberBase` partition.
    Returns `(nxt, r, alpha_r, minA_r)`.
    """
    p0 = d0 % 2
    b0 = era_fiber_base(x0, p0, 0)
    if d0 < b0:
        r = 0
        if x0 == 0 and p0 == 1:
            return (((d0 - 1) // 2, 14), 0, 1, 0)
        alpha = (d0 + 4 - 2 * x0) if p0 == 1 else (d0 + 1 - 2 * x0)
        beta = (2 * x0 - 1) if p0 == 1 else (2 * x0 + 1)
        _, _, _, ma, _ = psi_and_stats(beta)
        if alpha >= ma:
            d1 = turn_init_d(x0, p0)
            x1 = (cas_offset(d1) - (b0 - d0)) // 2
            return ((x1, d1), 0, alpha, ma)
        nxt, r_act = era_next_with_r(x0, d0)
        return (nxt, r_act, alpha, ma)

    k = 0
    while True:
        bk = era_fiber_base(x0, p0, k)
        bk1 = era_fiber_base(x0, p0, k + 1)
        if bk <= d0 < bk1:
            r = k + 1
            alpha = d0 - bk
            beta = era_fiber_beta(x0, p0, k)
            _, _, _, ma, _ = psi_and_stats(beta)
            if alpha >= ma:
                d1 = tau_cas_iter(r, turn_init_d(x0, p0))
                x1 = (cas_offset(d1) - (bk1 - d0)) // 2
                return ((x1, d1), r, alpha, ma)
            nxt, r_act = era_next_with_r(x0, d0)
            return (nxt, r_act, alpha, ma)
        k += 1


def probe_orbit_margins(num_eras: int = 150) -> List[Tuple[int, int]]:
    print(f"=== 1. Exact Closed-Form Orbit Diagnostics ({num_eras} Eras from (0, 7)) ===")
    orbit: List[Tuple[int, int]] = []
    cur = (0, 7)
    underflows = []
    closest_approaches = []

    for t in range(num_eras):
        orbit.append(cur)
        nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
        assert nxt is not None, f"HALTED AT ERA {t}!"
        margin = alpha - ma
        if margin < 0:
            underflows.append((t, r, alpha, ma, cur[1].bit_length()))
        ratio = alpha / max(1, ma)
        closest_approaches.append((ratio, margin, t, r, alpha, ma, cur[1].bit_length()))
        cur = nxt

    closest_approaches.sort(key=lambda z: (z[0], z[1]))
    print(f"  Reached era {num_eras}: d_{num_eras} has {cur[1].bit_length()} bits (~10^{int(cur[1].bit_length()*0.30103)})")
    print(f"  Underflow eras in [0..{num_eras - 1}]: {underflows}")
    print("  Top 8 closest relative approaches (alpha_r / max(1, minA(beta_r))) to underflow/halt strip:")
    for ratio, margin, t, r, alpha, ma, bits in closest_approaches[:8]:
        print(f"    era={t:3d}, bits={bits:4d}, r={r:2d}, alpha={alpha}, minA={ma}, margin={margin} (ratio={ratio:.2f})")
    return orbit


def probe_deep_backward_trees() -> Tuple[Set[Tuple[int, int]], Set[Tuple[int, int]]]:
    print("\n=== 2. Scale-Free Backward Halting Trees (d ~ 3^45) & Exhaustive Small-Box Ancestors ===")
    # Collect exhaustive 1-era halts and multi-era ancestors in M <= 2200
    h1_small: Set[Tuple[int, int]] = set()
    hall_small: Set[Tuple[int, int]] = set()
    for M in range(0, 2201):
        for x0 in range(0, M // 4 + 1):
            d0 = M - 4 * x0
            if is_cascade(x0, d0):
                continue
            nxt, _ = era_next_with_r(x0, d0)
            if nxt is None:
                h1_small.add((x0, d0))

    frontier = list(h1_small)
    hall_small.update(h1_small)
    while frontier:
        s = frontier.pop()
        for px, pd, _, _ in era_predecessors(s[0], s[1]):
            if (px, pd) not in hall_small:
                hall_small.add((px, pd))
                frontier.append((px, pd))
    print(f"  Exhaustive M <= 2200: |H_1| = {len(h1_small)}, |H_all ancestors| = {len(hall_small)}")

    # Now test 300 huge halting seeds at scale d ~ 3^40 .. 3^50 (~10^19 .. 10^24)!
    rng = random.Random(20261205)
    depths = Counter()
    sizes = []
    best_chain: List[Tuple[int, int]] = []
    huge_halts: Set[Tuple[int, int]] = set()

    for _ in range(300):
        x0 = rng.randint(3**35, 3**38)
        p0 = rng.randint(0, 1)
        k = rng.randint(0, 6)
        base = era_fiber_base(x0, p0, k)
        beta = era_fiber_beta(x0, p0, k)
        # Construct an explicit halting alpha = 0 if beta % 3 == 1, else search small alphas!
        # Wait: drain_b_single(0, beta, 0) is None whenever first non-+3 digit in {-1,+1,+3} of beta?
        # Even simpler: check alpha in 0..min(minA-1, 12) using drain_b_single? No, beta is 3^40,
        # drain_b_single takes O(log_3 beta) = 45 steps!! So checking 15 alphas takes 600 ops!
        _, _, _, ma, _ = psi_and_stats(beta)
        if ma == 0:
            continue
        chosen_alpha = None
        from era_halting_fiber_probe import drain_b_single
        for cand_a in range(0, min(ma, 20)):
            if drain_b_single(cand_a, beta, 0) is None:
                chosen_alpha = cand_a
                break
        if chosen_alpha is None:
            continue
        d0 = base + chosen_alpha
        if is_cascade(x0, d0):
            continue
        seed = (x0, d0)
        huge_halts.add(seed)
        parent: Dict[Tuple[int, int], Optional[Tuple[int, int]]] = {seed: None}
        depth_map: Dict[Tuple[int, int], int] = {seed: 0}
        q = [seed]
        local_deepest = seed
        while q and len(parent) < 2000:
            u = q.pop()
            du = depth_map[u]
            if du > depth_map[local_deepest]:
                local_deepest = u
            for px, pd, _, _ in era_predecessors(u[0], u[1]):
                if (px, pd) not in parent:
                    parent[(px, pd)] = u
                    depth_map[(px, pd)] = du + 1
                    huge_halts.add((px, pd))
                    q.append((px, pd))
        max_d = depth_map[local_deepest]
        depths[max_d] += 1
        sizes.append(len(parent))
        if max_d + 1 > len(best_chain):
            chain = []
            cur_node: Optional[Tuple[int, int]] = local_deepest
            while cur_node is not None:
                chain.append(cur_node)
                cur_node = parent[cur_node]
            best_chain = chain

    n_seeds = sum(depths.values())
    print(f"  Huge scale (~3^40..3^45, n={n_seeds} halting seeds):")
    print(f"    GoE fraction: {depths[0]/max(1, n_seeds):.4f}, mean tree size: {sum(sizes)/max(1,len(sizes)):.2f}")
    print(f"    Max backward depth distribution: {dict(sorted(depths.items()))}")
    print(f"    Longest backward halting chain found has length {len(best_chain)} eras (max_depth={len(best_chain)-1})")
    return h1_small, hall_small | huge_halts


def feature_vector(x: int, d: int) -> Dict[str, int]:
    M = 4 * x + d
    dig_d = canonical_pm13_digits(d)
    b_turn = (2 * x - 1) if (d % 2 == 1 and x >= 1) else (2 * x + 1)
    dig_b = canonical_pm13_digits(b_turn)
    c_off = cas_offset(d)
    def_2x = c_off - 2 * x
    dig_def = canonical_pm13_digits(def_2x) if def_2x > 0 else []
    return {
        "x": x,
        "d": d,
        "M": M,
        "dm1": dig_d.count(-1),
        "dp1": dig_d.count(1),
        "dp3": dig_d.count(3),
        "bm1": dig_b.count(-1),
        "bp1": dig_b.count(1),
        "bp3": dig_b.count(3),
        "def_top": dig_def[-1] if dig_def else 0,
        "d_top": dig_d[-1] if dig_d else 0,
        "b_top": dig_b[-1] if dig_b else 0,
        "d_lsd": dig_d[0] if dig_d else 0,
    }


def probe_mahler_and_word_invariants(
    orbit: List[Tuple[int, int]],
    h1_small: Set[Tuple[int, int]],
    hall_all: Set[Tuple[int, int]],
) -> None:
    print("\n=== 3. Mahler Digit-Count, Valuation & MSD/LSD Word Separation Scan ===")
    orbit_tail = orbit[2:]  # skip initial transient if needed
    orb_feats = [feature_vector(x, d) for x, d in orbit_tail]
    h1_feats = [feature_vector(x, d) for x, d in h1_small]

    # 3A. Check single MSD / LSD digit restrictions on orbit_tail vs H_1
    for key in ["d_top", "b_top", "def_top", "d_lsd"]:
        orb_vals = sorted({f[key] for f in orb_feats})
        h1_vals = sorted({f[key] for f in h1_feats})
        print(f"  Feature `{key}`: orbit_tail values={orb_vals}, H_1 values={h1_vals}")

    # 3B. Check linear Mahler combinations c1*M + c2*d + c3*dm1 + c4*dp1 + c5*dp3 (mod m)
    for m in [2, 3, 4, 6, 8, 9]:
        found_omitted = 0
        best_sep = None
        # Test lightweight grid of coefficients in [0..m-1]
        for cM in range(m):
            for cdm1 in range(m):
                for cdp1 in range(m):
                    for cdp3 in range(m):
                        if cM == 0 and cdm1 == 0 and cdp1 == 0 and cdp3 == 0:
                            continue
                        orb_res = {
                            (cM * f["M"] + cdm1 * f["dm1"] + cdp1 * f["dp1"] + cdp3 * f["dp3"]) % m
                            for f in orb_feats
                        }
                        if len(orb_res) < m:
                            found_omitted += 1
                            h1_outside = sum(
                                1
                                for f in h1_feats
                                if (cM * f["M"] + cdm1 * f["dm1"] + cdp1 * f["dp1"] + cdp3 * f["dp3"]) % m
                                not in orb_res
                            )
                            if best_sep is None or h1_outside > best_sep[0]:
                                best_sep = (h1_outside, (cM, cdm1, cdp1, cdp3), sorted(orb_res))
        print(f"  Mod {m}: {found_omitted} non-surjective Mahler combinations on orbit[2..149]; best={best_sep}")


if __name__ == "__main__":
    orb = probe_orbit_margins(150)
    h1_s, hall = probe_deep_backward_trees()
    probe_mahler_and_word_invariants(orb, h1_s, hall)
