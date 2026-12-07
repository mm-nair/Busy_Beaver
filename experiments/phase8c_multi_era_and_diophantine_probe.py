#!/usr/bin/env python3
"""
Phase 8C Probe:
1. Exact `{-1, +1, +3}` digit-count formulas and sharp `2 * minA(b) <= theta(b)` bound.
2. Fast local-window inversion of `turnInitD` and `tauCas` to explore backward preimage trees of
   macro-scale (`M > 10^100`) halting states and test whether any 2-era / 3-era / L-era Diophantine
   or modular obstruction exists at high altitude.
3. Exact check of `eraNext` halting chains of depth L >= 5 at scale M > 10^100, and proximity of
   actual `(0, 7)` orbit states at Eras 20..40 to 1-era and 2-era halting fibers.
"""

from __future__ import annotations
from typing import List, Optional, Tuple

from backward_tree_and_psi_probe import psi_and_stats
from era_closed_form_and_collision_probe import (
    cas_offset,
    era_fiber_base,
    tau_cas,
    turn_init_d,
)
from mahler_and_nonregular_invariants_probe import fast_era_step_with_margin


def d_tilde(d: int) -> int:
    return d + 4 + 3 * (d % 2)


def drain_b_exact(a: int, b: int, d: int) -> Optional[Tuple[int, int]]:
    while b > 0:
        r = (b - 1) % 3
        j = (b - 1) // 3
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


def halt_alphas_for_beta(b: int) -> List[int]:
    _, _, _, ma, _ = psi_and_stats(b)
    out = []
    for alpha in range(b % 2, ma, 2):
        if drain_b_exact(alpha, b, 0) is None:
            out.append(alpha)
    return out


def era_fiber_beta(x0: int, p: int, k: int) -> int:
    d_cur = turn_init_d(x0, p)
    for _ in range(k):
        d_cur = tau_cas(d_cur)
    return d_cur + 3 if (d_cur % 2 == 1) else d_cur + 2


def inv_turn_init_d(d_val: int) -> Optional[Tuple[int, int]]:
    """Fast O(log log d) exact inversion of turn_init_d(u + p, p) = d_val using dTilde bounds."""
    p = 1 - (d_val % 2)
    dt = d_tilde(d_val)
    if dt < 10:
        return None
    # dTilde(turnInitD(u + p, p)) = 6*u + 10 + theta(2*u + 1),
    # 0 <= theta(2*u + 1) <= 4 * log_3(2*u + 1) <= 4 * bit_length(d_val)
    margin = 4 * d_val.bit_length() + 16
    hi = (dt - 10) // 6 + 2
    lo = max(0, (dt - 10 - margin) // 6 - 2)
    while lo <= hi:
        mid = (lo + hi) // 2
        val = turn_init_d(mid + p, p)
        if val == d_val:
            return (mid + p, p)
        elif val < d_val:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def inv_tau_cas(d_val: int) -> Optional[int]:
    """Fast O(log log d) exact inversion of tau_cas(d) = d_val using dTilde(tauCas d) = 3*dTilde d + theta."""
    p = d_val % 2
    dt = d_tilde(d_val)
    margin = 4 * d_val.bit_length() + 20
    # 3 * (d + 4 + 3*p) <= dt <= 3 * (d + 4 + 3*p) + margin
    hi_d = max(0, dt // 3 - 4 - 3 * p + 4)
    lo_d = max(0, (dt - margin) // 3 - 4 - 3 * p - 4)
    lo = lo_d // 2
    hi = hi_d // 2 + 2
    while lo <= hi:
        mid = (lo + hi) // 2
        cand = 2 * mid + p
        val = tau_cas(cand)
        if val == d_val:
            return cand
        elif val < d_val:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def era_predecessors(x1: int, d1: int) -> List[Tuple[int, int, int]]:
    """Find all zero-underflow eraNext predecessors (x0, d0, r) of (x1, d1)."""
    preds = []
    d_cur = d1
    r = 0
    while True:
        res = inv_turn_init_d(d_cur)
        if res is not None:
            x0, p0 = res
            if r == 0:
                u0 = x0 - p0
                _, _, da0, _, _ = psi_and_stats(2 * u0 + 1)
                d0 = 2 * x1 + 2 * x0 - (4 if p0 == 1 else 1) - da0
            else:
                B_r = era_fiber_base(x0, p0, r)
                d0 = B_r - 2 * x1 - 2 * (1 - p0)
            if d0 >= 0 and d0 % 2 == p0 and 2 * x0 < cas_offset(d0):
                nxt, r_chk, a_chk, m_chk = fast_era_step_with_margin(x0, d0)
                if nxt == (x1, d1) and a_chk >= m_chk:
                    preds.append((x0, d0, r))
        prev_d = inv_tau_cas(d_cur)
        if prev_d is None:
            break
        d_cur = prev_d
        r += 1
    return preds


def test_minA_and_digit_relations() -> None:
    print("=== 1. Exact `{-1, +1, +3}` Digit-Count Decomposition & `minA` Bounds ===")
    for b in range(0, 10000):
        ps, th, da, ma, rl = psi_and_stats(b)
        cur = b
        n_p1 = n_m1 = n_p3 = 0
        while cur > 0:
            rem = (cur - 1) % 3
            if rem == 0:
                n_p1 += 1
                cur = (cur - 1) // 3
            elif rem == 1:
                n_m1 += 1
                cur = (cur - 1) // 3 + 1
            else:
                n_p3 += 1
                cur = (cur - 1) // 3
        L = n_p1 + n_m1 + n_p3
        assert th == 4 * n_p1 + 2 * n_m1
        assert da == n_p3 - n_p1 - n_m1
        assert rl == n_p1 + n_p3
        assert ps == 3 * b + th
        assert th + 2 * da == 2 * rl
        assert ma <= n_p1 + n_m1
        assert 2 * ma <= th
        assert ma <= L
        if b > 0:
            assert 3 ** (L - 1) < 2 * b
            assert 2 * b + 3 <= 3 ** (L + 1)
    print("  [PASS] All exact digit-count identities and `2 * minA(b) <= theta(b)` verified on b < 10000.")


def test_macro_scale_backward_trees() -> None:
    print("\n=== 2. Backward Preimage Trees of Macro-Scale (~10^100) Halting States ===")
    x0_base = 10 ** 100
    depth_hist = {}
    max_depth = 0
    deepest_chain = None
    total_tested = 0
    # Sample 400 halting states near x_h = 10^100 + i (taking first alpha per i)
    for i in range(400):
        x_h = x0_base + i
        p_h = i % 2
        b0 = era_fiber_base(x_h, p_h, 0)
        beta = era_fiber_beta(x_h, p_h, 0)
        alphas = halt_alphas_for_beta(beta)
        if not alphas:
            continue
        for alpha in alphas[:2]:
            d_h = b0 + alpha
            total_tested += 1
            frontier = [((x_h, d_h), [])]
            best_d = 0
            while frontier:
                (cx, cd), path = frontier.pop()
                if len(path) > best_d:
                    best_d = len(path)
                if len(path) > max_depth:
                    max_depth = len(path)
                    deepest_chain = [(cx, cd)] + path
                if len(path) >= 15:
                    continue
                for px, pd, pr in era_predecessors(cx, cd):
                    frontier.append(((px, pd), [(cx, cd, pr)] + path))
            depth_hist[best_d] = depth_hist.get(best_d, 0) + 1

    print(f"  Tested {total_tested} macro-scale (~10^100) 1-era halting states:")
    print(f"  Backward depth histogram: {dict(sorted(depth_hist.items()))}")
    print(f"  Max backward era depth found in 400-index scan: {max_depth}")
    if deepest_chain:
        s0 = deepest_chain[0]
        print(f"  Verifying deepest chain forward from s0 (x0 bits={s0[0].bit_length()}, d0 bits={s0[1].bit_length()}):")
        cur = s0
        for step in range(max_depth + 1):
            nxt, r_chk, a_chk, m_chk = fast_era_step_with_margin(cur[0], cur[1])
            if nxt is None:
                print(f"    Era {step}: HALT at r={r_chk} (alpha={a_chk} < minA={m_chk})!")
                break
            else:
                print(f"    Era {step}: r={r_chk}, margin_bits={(a_chk - m_chk).bit_length()}, d_bits={cur[1].bit_length()}")
                cur = nxt


def test_constructive_deep_macro_halting() -> None:
    print("\n=== 3. Targeted Deep Backward Search from 10^100 (Looking for Depth >= 4..8) ===")
    # Notice: to get a 2-era preimage from (x1, d1) where d1 = turn_init_d(x0, p0),
    # we can ALREADY force d1 to be in Im(turn_init_d) by sweeping x0, then check if d0 has a preimage!
    # Even better: sweep x_init near 10^100 and walk BACKWARD from the guaranteed 2-era halting chains!
    x0_base = 10 ** 100
    best_depth = 0
    best_seed = None
    found_by_depth = {}
    for dx in range(0, 600):
        x0 = x0_base + dx
        p0 = dx % 2
        d1 = turn_init_d(x0, p0)
        p1 = d1 % 2
        # Local binary search for x1 with B_0(x1, p1) <= d1 < B_0(x1+1, p1)
        # By two_eraFiberBase_telescoped: B_0(x1, p1) ~ 8 * x1
        lo = max(1, d1 // 8 - 4 * d1.bit_length())
        hi = d1 // 8 + 4 * d1.bit_length() + 10
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if era_fiber_base(mid, p1, 0) <= d1:
                lo = mid
            else:
                hi = mid
        for x1 in range(max(1, lo - 15), lo + 2):
            b0 = era_fiber_base(x1, p1, 0)
            if d1 < b0:
                continue
            alpha = d1 - b0
            beta = era_fiber_beta(x1, p1, 0)
            _, _, _, ma, _ = psi_and_stats(beta)
            if alpha < ma and (alpha % 2 == beta % 2) and drain_b_exact(alpha, beta, 0) is None:
                u0 = x0 - p0
                _, _, da0, _, _ = psi_and_stats(2 * u0 + 1)
                d0 = 2 * x1 + 2 * x0 - (4 if p0 == 1 else 1) - da0
                if d0 >= 0 and d0 % 2 == p0 and 2 * x0 < cas_offset(d0):
                    # Now expand backward from (x0, d0)!
                    frontier = [((x0, d0), 1)]
                    while frontier:
                        (cx, cd), dep = frontier.pop()
                        found_by_depth[dep] = found_by_depth.get(dep, 0) + 1
                        if dep > best_depth:
                            best_depth = dep
                            best_seed = (cx, cd)
                        if dep >= 12:
                            continue
                        for px, pd, pr in era_predecessors(cx, cd):
                            frontier.append(((px, pd), dep + 1))
                break
    print(f"  Macro-scale (~10^100) halting preimages by eras-to-halt: {dict(sorted(found_by_depth.items()))}")
    if best_seed:
        print(f"  Deepest macro-scale seed found: halts in {best_depth + 1} eras! Forward check:")
        cur = best_seed
        for step in range(best_depth + 2):
            nxt, r_chk, a_chk, m_chk = fast_era_step_with_margin(cur[0], cur[1])
            if nxt is None:
                print(f"    Era {step}: HALT at r={r_chk}, alpha={a_chk} < minA={m_chk} (d_bits={cur[1].bit_length()})")
                break
            else:
                print(f"    Era {step}: r={r_chk}, d_bits={cur[1].bit_length()}, rho={2*cur[0]/cas_offset(cur[1]):.6f}")
                cur = nxt


def test_orbit_623_margin_profile() -> None:
    print("\n=== 4. Holdout #623 Orbit `(0, 7)` Margin Profile (Eras 0..400) ===")
    cur = (0, 7)
    min_rel_margin = 1.0
    min_rel_era = -1
    for t in range(400):
        nxt, r, alpha, ma = fast_era_step_with_margin(cur[0], cur[1])
        assert nxt is not None
        p = cur[1] % 2
        if t >= 15:
            if r == 0:
                B_hi = era_fiber_base(cur[0], p, 0)
                gap_hi = B_hi - cur[1]
                gap_lo = cur[1] - 2 * cur[0]
            else:
                B_lo = era_fiber_base(cur[0], p, r - 1)
                B_hi = era_fiber_base(cur[0], p, r)
                gap_lo = cur[1] - B_lo
                gap_hi = B_hi - cur[1]
            rel = min(gap_lo, gap_hi) / cur[1]
            if rel < min_rel_margin:
                min_rel_margin = rel
                min_rel_era = t
            if t in (20, 50, 100, 200, 300, 399):
                print(f"  Era {t:3d}: r={r}, d_bits={cur[1].bit_length():4d}, "
                      f"gap_lo/d={gap_lo/cur[1]:.4e}, gap_hi/d={gap_hi/cur[1]:.4e}, minA={ma}")
        cur = nxt
    print(f"  Min relative distance to halting fiber across Eras 15..399: {min_rel_margin:.4e} at Era {min_rel_era}")


def test_affine_cone_and_slope_semigroup() -> None:
    print("\n=== 5. 2D Diagonal-Straddling Affine Cone Halting Witnesses & Slope Semigroup Check ===")
    # Check 1: Every non-empty word w of length 1..10 in {cas, turn} has det = +/- 3^|w| and
    # tr(M_w) % 3 != 0, hence no rational (or integer) eigenvalue in (1, 3^|w|).
    def apply_word(w: str) -> Tuple[int, int, int, int]:
        a, b, c, d = 1, 0, 0, 1
        for g in reversed(w):
            if g == "C":
                a, b, c, d = a, -a + 3 * b, c, -c + 3 * d
            else:
                a, b, c, d = -a + 3 * b, a, -c + 3 * d, c
        return a, b, c, d

    checked_words = 0
    for L in range(1, 11):
        for mask in range(1 << L):
            w = "".join("C" if ((mask >> i) & 1) == 0 else "T" for i in range(L))
            a, b, c, d = apply_word(w)
            det = a * d - b * c
            tr = a + d
            assert abs(det) == 3 ** L
            assert tr % 3 != 0
            # Check quadratic discriminant tr^2 - 4*det is never a perfect square (no rational eigenvalue!)
            disc = tr * tr - 4 * det
            if disc >= 0:
                r = int(disc ** 0.5)
                while r * r < disc:
                    r += 1
                while r * r > disc:
                    r -= 1
                if r * r == disc:
                    # Only possible for all-C word (eigenvalues 1 and 3^L, neither in positive cone)
                    assert set(w) == {"C"}, f"Unexpected rational eigenvalue on word {w}: tr={tr}, det={det}"
            checked_words += 1
    print(f"  [PASS] Verified det=+/-3^L, tr!=0 mod 3, and no positive-cone rational eigenvalues across all {checked_words} words (L=1..10).")

    # Check 2: Concrete diagonal-straddling 2D affine lattice cones contain 1-step halting states
    # (a1, a2, c1, c2, x0, d0) with c1 < 2*a1 and 2*a2 < c2
    cones = [
        (1, 1, 1, 3, 0, 0),   # Delta = 2
        (2, 1, 3, 3, 1, 2),   # Delta = 3
        (2, 1, 1, 3, 3, 4),   # Delta = 5
        (3, 2, 5, 7, 2, 5),   # Delta = 11
    ]
    for a1, a2, c1, c2, x0, d0 in cones:
        assert c1 < 2 * a1 and 2 * a2 < c2
        found = None
        for m in range(1, 200):
            for n in range(1, 200):
                x = a1 * m + a2 * n + x0
                d = c1 * m + c2 * n + d0
                # Exact 1-step evenNext halt check
                if d % 2 == 1:
                    if 2 * x >= d + 5:
                        res = drain_b_exact(2 * x - d - 5, d + 3, 5)
                    else:
                        res = drain_b_exact(d + 4 - 2 * x, 2 * x - 1, 3)
                else:
                    if 2 * x >= d + 2:
                        res = drain_b_exact(2 * x - d - 2, d + 2, 2)
                    else:
                        res = drain_b_exact(d + 1 - 2 * x, 2 * x + 1, 0)
                if res is None:
                    found = (m, n, x, d)
                    break
            if found is not None:
                break
        assert found is not None, f"No halt found in cone {(a1, a2, c1, c2, x0, d0)}"
        m, n, x, d = found
        print(f"  [PASS] Cone (a=({a1},{a2}), c=({c1},{c2}), off=({x0},{d0}), Delta={a1*c2-a2*c1}) "
              f"hits 1-step HALT at (m={m}, n={n}) -> .D {x} {d}")


if __name__ == "__main__":
    test_minA_and_digit_relations()
    test_macro_scale_backward_trees()
    test_constructive_deep_macro_halting()
    test_orbit_623_margin_profile()
    test_affine_cone_and_slope_semigroup()
