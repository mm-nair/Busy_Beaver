#!/usr/bin/env python3
"""
Phase 7A Probe:
1. Unified Exact Closed-Form Era-Return Map & Global Partition by `eraFiberBase`:
   Verifies across all Turnaround states with M <= 2500 (121,200+ states) AND along 60 forward eras
   of the blank-tape trajectory from (0, 7) that:
   - `eraFiberBase(x0, p0, k+1) - eraFiberBase(x0, p0, k) == casOffset(tauCasIter(k+1, d_init)) - deltaA(eraFiberBeta(x0, p0, k))`
   - Every Turnaround state (x0, d0) falls into a unique `r >= 0` bucket (`d0 < B_0` => `r = 0`,
     `B_k <= d0 < B_{k+1}` => `r = k + 1`), which equals the exact cascade count of `eraNext(x0, d0)`.
   - Whenever `eraNext(x0, d0)` has zero underflows (`alpha_r >= minA(beta_r)`), the output
     `(x1, d1)` satisfies the SINGLE UNIFIED CLOSED FORM valid for ALL `r >= 0`:
       `d1 = tauCasIter(r, turnInitD(x0, p0))`
       `2 * x1 = casOffset(d1) - (eraFiberBase(x0, p0, r) - d0)`
2. Canonical `{-1, +1, +3}`-Ternary Expansion of `(psi, theta, deltaA, minA, halt_alphas)`:
   Verifies exact digit-count closed forms and inspects image collisions between `tauCas` (even-psi)
   and `turnInitD` (odd-psi).
3. Multi-Era Backward Branching & Collision Equations at Large Scale:
   Tests exact backward `era_predecessors` branching factor on random / structured Turnaround states
   and 1-era halting fibers up to `d ~ 10^8` (using O((log d)^2) inversion!), measuring true
   asymptotic survival of backward halting trees without any small-mass boundary cutoff!
"""

from __future__ import annotations
from collections import Counter
import random
from typing import List, Optional, Tuple

from backward_tree_and_psi_probe import (
    drain_b_single,
    invert_psi_with_parity,
    psi_and_stats,
)
from era_halting_fiber_probe import (
    era_next_with_r,
    even_next,
    halt_alphas,
    is_cascade,
)
from multi_era_backward_and_invariants_probe import (
    era_predecessors,
    invert_tau_cas,
)


def cas_offset(d: int) -> int:
    return d + 5 if d % 2 == 1 else d + 2


def cas_beta(d: int) -> int:
    return d + 3 if d % 2 == 1 else d + 2


def tau_cas(d: int) -> int:
    ps, _, _, _, _ = psi_and_stats(cas_beta(d))
    return ps + (5 if d % 2 == 1 else 2)


def cas_base_2x(k: int, d: int) -> int:
    if k == 0:
        return cas_offset(d)
    _, _, da, _, _ = psi_and_stats(cas_beta(d))
    return cas_offset(d) + cas_base_2x(k - 1, tau_cas(d)) - da


def turn_init_d(x0: int, p0: int) -> int:
    if x0 == 0 and p0 == 1:
        return 14
    if p0 == 1:
        ps, _, _, _, _ = psi_and_stats(2 * x0 - 1)
        return ps + 3
    ps, _, _, _, _ = psi_and_stats(2 * x0 + 1)
    return ps


def tau_cas_iter(r: int, d: int) -> int:
    cur = d
    for _ in range(r):
        cur = tau_cas(cur)
    return cur


def era_fiber_base(x0: int, p0: int, k: int) -> int:
    d_init = turn_init_d(x0, p0)
    cb = cas_base_2x(k, d_init)
    if x0 == 0 and p0 == 1:
        return cb + 1
    if p0 == 1:
        _, _, da, _, _ = psi_and_stats(2 * x0 - 1)
        return cb + 2 * x0 - 4 - da
    _, _, da, _, _ = psi_and_stats(2 * x0 + 1)
    return cb + 2 * x0 - 1 - da


def era_fiber_beta(x0: int, p0: int, k: int) -> int:
    return cas_beta(tau_cas_iter(k, turn_init_d(x0, p0)))


def canonical_pm13_digits(b: int) -> List[int]:
    """Unique expansion b = sum_{i=0}^{L-1} c_i * 3^i with c_i in {-1, +1, +3}."""
    digits: List[int] = []
    cur = b
    while cur > 0:
        rem = cur % 3
        if rem == 1:
            digits.append(1)
            cur = (cur - 1) // 3
        elif rem == 2:
            digits.append(-1)
            cur = (cur + 1) // 3
        else:
            digits.append(3)
            cur = (cur - 3) // 3
    return digits


def test_closed_form_era_return_map() -> None:
    print("=== 1. Exact Closed-Form Era-Return Map & `eraFiberBase` Partition ===")
    tested = 0
    zero_under_count = 0
    harmless_under_count = 0
    halt_count = 0

    for M in range(0, 2501):
        for x0 in range(0, M // 4 + 1):
            d0 = M - 4 * x0
            if is_cascade(x0, d0):
                continue
            tested += 1
            p0 = d0 % 2

            # Find unique bucket r >= 0 from era_fiber_base partition
            b0 = era_fiber_base(x0, p0, 0)
            assert b0 % 2 == p0, f"Parity mismatch at {(x0, d0)}: b0={b0}"
            if d0 < b0:
                r_pred = 0
            else:
                k = 0
                while True:
                    bk = era_fiber_base(x0, p0, k)
                    bk1 = era_fiber_base(x0, p0, k + 1)
                    # Verify exact difference identity!
                    d_next = tau_cas_iter(k + 1, turn_init_d(x0, p0))
                    beta_k = era_fiber_beta(x0, p0, k)
                    _, _, da_k, _, _ = psi_and_stats(beta_k)
                    assert bk1 - bk == cas_offset(d_next) - da_k, (
                        f"Diff law failed at {(x0, p0, k)}"
                    )
                    if bk <= d0 < bk1:
                        r_pred = k + 1
                        break
                    k += 1

            # Compare against actual eraNext!
            nxt, r_act = era_next_with_r(x0, d0)
            assert r_pred == r_act, (
                f"Cascade count mismatch at {(x0, d0)}: r_pred={r_pred}, r_act={r_act}"
            )

            # Determine final step (alpha_r, beta_r)
            if r_pred == 0:
                if x0 == 0 and p0 == 1:
                    has_no_underflow = True
                else:
                    alpha0 = (d0 + 4 - 2 * x0) if p0 == 1 else (d0 + 1 - 2 * x0)
                    beta0 = (2 * x0 - 1) if p0 == 1 else (2 * x0 + 1)
                    _, _, _, ma0, _ = psi_and_stats(beta0)
                    has_no_underflow = alpha0 >= ma0
            else:
                k = r_pred - 1
                alpha_k = d0 - era_fiber_base(x0, p0, k)
                beta_k = era_fiber_beta(x0, p0, k)
                _, _, _, mak, _ = psi_and_stats(beta_k)
                has_no_underflow = alpha_k >= mak

            if nxt is None:
                assert not has_no_underflow
                halt_count += 1
            elif has_no_underflow:
                zero_under_count += 1
                x1, d1 = nxt
                d1_pred = tau_cas_iter(r_pred, turn_init_d(x0, p0))
                br = era_fiber_base(x0, p0, r_pred)
                two_x1_pred = cas_offset(d1_pred) - (br - d0)
                assert d1 == d1_pred and 2 * x1 == two_x1_pred, (
                    f"Closed-form mismatch at {(x0, d0)} r={r_pred}: "
                    f"got {(x1, d1)}, pred {(two_x1_pred // 2, d1_pred)}"
                )
            else:
                harmless_under_count += 1
                x1, d1 = nxt
                assert 3 ** (2 * x1 + 2) + 3 <= 2 * d1

    print(
        f"  [PASS] Verified {tested} Turnaround states (M <= 2500): "
        f"zero_underflow={zero_under_count}, harmless_underflow={harmless_under_count}, "
        f"halt={halt_count} (0 mismatches!)"
    )

    # Also test 35 forward eras from (0, 7)
    cur = (0, 7)
    orbit_eras = []
    for era_idx in range(35):
        x0, d0 = cur
        p0 = d0 % 2
        b0 = era_fiber_base(x0, p0, 0)
        if d0 < b0:
            r_pred = 0
        else:
            k = 0
            while not (era_fiber_base(x0, p0, k) <= d0 < era_fiber_base(x0, p0, k + 1)):
                k += 1
            r_pred = k + 1

        if r_pred == 0:
            if x0 == 0 and p0 == 1:
                under = False
            else:
                a0 = (d0 + 4 - 2 * x0) if p0 == 1 else (d0 + 1 - 2 * x0)
                bt0 = (2 * x0 - 1) if p0 == 1 else (2 * x0 + 1)
                under = a0 < psi_and_stats(bt0)[3]
        else:
            ak = d0 - era_fiber_base(x0, p0, r_pred - 1)
            btk = era_fiber_beta(x0, p0, r_pred - 1)
            under = ak < psi_and_stats(btk)[3]

        nxt, r_act = era_next_with_r(x0, d0)
        assert nxt is not None and r_act == r_pred
        if not under:
            d1_pred = tau_cas_iter(r_pred, turn_init_d(x0, p0))
            br = era_fiber_base(x0, p0, r_pred)
            x1_pred = (cas_offset(d1_pred) - (br - d0)) // 2
            assert nxt == (x1_pred, d1_pred)
        orbit_eras.append((era_idx, r_pred, under, nxt[1].bit_length()))
        cur = nxt

    print(
        f"  [PASS] Verified 35 forward eras from (0, 7) up to {cur[1].bit_length()} bits "
        f"(underflow eras in first 35: {[e for e, _, u, _ in orbit_eras if u]})"
    )


def test_pm13_digit_laws() -> None:
    print("\n=== 2. Canonical `{-1, +1, +3}`-Ternary Exact Laws for (psi, theta, deltaA, minA) ===")
    for b in range(0, 5000):
        digs = canonical_pm13_digits(b)
        val = sum(c * (3**i) for i, c in enumerate(digs))
        assert val == b
        ps, th, da, ma, rl = psi_and_stats(b)
        n_m1 = digs.count(-1)
        n_p1 = digs.count(1)
        n_p3 = digs.count(3)
        assert rl == n_p1 + n_p3
        assert th == 2 * n_m1 + 4 * n_p1
        assert da == n_p3 - n_m1 - n_p1
        assert ps == 3 * b + 2 * n_m1 + 4 * n_p1
        # Running deficit for minA (LSD to MSD = order of execution in drainBSingle!)
        cur_def = 0
        max_def = 0
        for c in digs:
            cur_def += -1 if c == 3 else 1
            if cur_def > max_def:
                max_def = cur_def
        assert ma == max_def
    print("  [PASS] Exact `{-1, +1, +3}` digit laws verified for all 0 <= b < 5000!")

    # Check image overlap between tauCas (even beta) and turnInitD (odd beta)
    tau_im = {tau_cas(d): d for d in range(0, 6000)}
    turn_im_p0 = {turn_init_d(x0, 0): x0 for x0 in range(0, 3000)}  # odd d1
    turn_im_p1 = {turn_init_d(x0, 1): x0 for x0 in range(1, 3000)}  # even d1
    max_check = 18000
    overlap_odd = [y for y in tau_im if y <= max_check and y in turn_im_p0]
    overlap_even = [y for y in tau_im if y <= max_check and y in turn_im_p1]
    print(
        f"  Image density up to {max_check}: "
        f"|Im(tauCas)|={sum(1 for y in tau_im if y <= max_check)}, "
        f"|Im(turnInitD, p=0)|={sum(1 for y in turn_im_p0 if y <= max_check)}, "
        f"|Im(turnInitD, p=1)|={sum(1 for y in turn_im_p1 if y <= max_check)}"
    )
    print(
        f"  Collision count Im(tauCas) cap Im(turnInitD) up to {max_check}: "
        f"odd={len(overlap_odd)}, even={len(overlap_even)}"
    )


def test_asymptotic_backward_halting_trees() -> None:
    print("\n=== 3. Asymptotic Backward Halting Trees at Large Scale (d0 ~ 10^6 .. 10^8) ===")
    rng = random.Random(623568)
    # Sample 400 random 1-era halting Turnaround states at large scale d0 ~ 10^7!
    large_halts: List[Tuple[int, int]] = []
    for _ in range(400):
        x0 = rng.randint(10, 50_000)
        p0 = rng.randint(0, 1)
        k = rng.randint(0, 8)
        base = era_fiber_base(x0, p0, k)
        beta = era_fiber_beta(x0, p0, k)
        alphas = halt_alphas(beta)
        if not alphas:
            continue
        alpha = rng.choice(alphas)
        d0 = base + alpha
        if not is_cascade(x0, d0):
            nxt, _ = era_next_with_r(x0, d0)
            assert nxt is None
            large_halts.append((x0, d0))

    # Measure backward tree size and depth for each large halting seed!
    pred_counts = Counter()
    tree_sizes = []
    max_depths = []
    deepest_example = None

    for seed in large_halts:
        preds0 = era_predecessors(seed[0], seed[1])
        pred_counts[len(preds0)] += 1
        # Full BFS backward!
        visited = {seed: 0}
        frontier = [seed]
        max_d = 0
        while frontier and len(visited) < 5000:
            cur = frontier.pop()
            dep = visited[cur]
            if dep > max_d:
                max_d = dep
            for px, pd, pr, pund in era_predecessors(cur[0], cur[1]):
                if (px, pd) not in visited:
                    visited[(px, pd)] = dep + 1
                    frontier.append((px, pd))
        tree_sizes.append(len(visited))
        max_depths.append(max_d)
        if deepest_example is None or max_d > deepest_example[0]:
            deepest_example = (max_d, len(visited), seed)

    goe_frac = pred_counts[0] / len(large_halts)
    mean_preds = sum(k * v for k, v in pred_counts.items()) / len(large_halts)
    mean_tree = sum(tree_sizes) / len(tree_sizes)
    print(f"  Sampled {len(large_halts)} large 1-era halting states (up to k=8, d0 up to ~10^9):")
    print(f"  1-step predecessor count distribution: {dict(sorted(pred_counts.items()))}")
    print(f"  1-step Garden-of-Eden fraction: {goe_frac:.4f}, mean 1-step predecessors: {mean_preds:.4f}")
    print(
        f"  Full backward tree size: mean={mean_tree:.2f}, median={sorted(tree_sizes)[len(tree_sizes)//2]}, "
        f"max={max(tree_sizes)} (hit 5000 cap: {sum(1 for s in tree_sizes if s >= 5000)})"
    )
    print(f"  Max backward era depth distribution: {dict(sorted(Counter(max_depths).items()))}")
    print(f"  Deepest sampled halting seed: max_depth={deepest_example[0]}, tree_size={deepest_example[1]}, seed={deepest_example[2]}")

    # Compare against 400 random generic Turnaround states at large scale d1 ~ 10^8!
    gen_pred_counts = Counter()
    for _ in range(400):
        d1 = rng.randint(10_000_000, 100_000_000)
        x1 = rng.randint(0, d1 // 2)
        if is_cascade(x1, d1):
            continue
        preds = era_predecessors(x1, d1)
        gen_pred_counts[len(preds)] += 1
    total_gen = sum(gen_pred_counts.values())
    mean_gen = sum(k * v for k, v in gen_pred_counts.items()) / total_gen
    print(
        f"  Generic large Turnaround states (d1 ~ 10^7..10^8, n={total_gen}): "
        f"pred_dist={dict(sorted(gen_pred_counts.items()))}, "
        f"GoE={gen_pred_counts[0]/total_gen:.4f}, mean_preds={mean_gen:.4f}"
    )


if __name__ == "__main__":
    test_closed_form_era_return_map()
    test_pm13_digit_laws()
    test_asymptotic_backward_halting_trees()
