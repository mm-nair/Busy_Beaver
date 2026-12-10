#!/usr/bin/env python3
"""
Phase 3 Mathematical Probe:
1. Exact Mass-Length-Underflow Conservation Law:
     2*a' + d' = 2*alpha + 3*beta + delta + 2*L - U
2. Exact Autonomous Skew-Linear Transducer Decomposition of `drainB` and `evenNext`:
   - Pure b-map Phi(b), stopping length L(b), net shift DeltaA(b), threshold Amin(b)
   - Autonomous cascade map d_{t+1} = g_cas(d_t) and turnaround map d_{t+1} = g_turn(a_t, d_t % 2)
3. Exact structure and cardinality of the halting fiber
     H(beta) = { alpha >= 0 : alpha % 2 == beta % 2 and drainB(alpha, beta, 0) is None }
4. High-horizon trajectory analysis of #623 (up to 10,000+ high-level steps) via era decomposition.
"""

import sys
import math
from collections import Counter

sys.set_int_max_str_digits(100000)


def evalA_instrumented(a: int, k: int, m: int):
    """Returns (None, steps, underflow) or ((a1, b1, d1), steps, underflow)."""
    steps = 0
    while True:
        r, q = k % 3, k // 3
        if a == 0:
            if r == 2:
                return (1, q, m), steps, 0
            if r == 0:
                return None, steps, 0
            return (0, q, m), steps, 1
        else:
            if r == 2:
                return (a + 1, q, m), steps, 0
            if r == 0:
                return (a - 1, q, m + 2), steps, 0
            a, k, m = a - 1, q, m + 2 * q + 3
            steps += 1


def drainB_instrumented(alpha: int, beta: int, delta: int):
    """Returns (None, L, U) or ((a', d'), L, U)."""
    a, b, d = alpha, beta, delta
    L = 0
    U = 0
    while b > 0:
        res, _, u = evalA_instrumented(a, b - 1, d + 2 * b + 3)
        L += 1
        U += u
        if res is None:
            return None, L, U
        a, b, d = res
    return (a, d), L, U


def v3_and_u(n: int):
    r = 0
    while n % 3 == 0:
        n //= 3
        r += 1
    return r, n


def b_intrinsic(beta: int):
    """
    Computes the intrinsic b-only invariants (L(beta), DeltaA(beta), Amin(beta), halt_alpha_no_prior_underflow)
    for the non-underflowing transducer Phi(b).
    """
    b = beta
    L = 0
    delta_A = 0
    a_min = 0
    no_underflow_halts = []
    while b > 0:
        r, u = v3_and_u(2 * b - 1)
        if u % 6 == 1:
            # Halts without prior underflow if a + delta_A == r and a >= a_min
            cand_alpha = r - delta_A
            if cand_alpha >= a_min:
                no_underflow_halts.append(cand_alpha)
            req = (r + 1) - delta_A
            if req > a_min:
                a_min = req
            delta_A += -r - 1
            b = (u - 1) // 6
        else:
            assert u % 6 == 5
            req = r - delta_A
            if req > a_min:
                a_min = req
            delta_A += -r + 1
            b = (u - 5) // 6
        L += 1
    return L, delta_A, a_min, no_underflow_halts


def main():
    print("=== 1. Verifying Exact Mass Conservation & Skew-Linear Formula ===")
    checked = 0
    for beta in range(0, 400):
        L_b, dA_b, amin_b, nu_halts = b_intrinsic(beta)
        for alpha in range(0, amin_b + 8):
            res, L, U = drainB_instrumented(alpha, beta, 7)
            checked += 1
            if res is not None:
                ap, dp = res
                lhs = 2 * ap + dp
                rhs = 2 * alpha + 3 * beta + 7 + 2 * L - U
                assert lhs == rhs, f"Mass conservation failed at ({alpha}, {beta}): {lhs} != {rhs}"
                if alpha >= amin_b:
                    assert U == 0 and L == L_b
                    assert ap == alpha + dA_b
                    assert dp == 3 * beta + 7 + 2 * L_b - 2 * dA_b
            else:
                assert alpha < amin_b, f"Halted above amin_b at ({alpha}, {beta})"
    print(f"[PASS] Verified exact mass conservation & skew-linear formula on {checked} pairs.")

    print("\n=== 2. Cardinality & Structure of Same-Parity Halting Fiber H(beta) ===")
    fiber_sizes = Counter()
    underflow_halts = 0
    non_underflow_halts = 0
    examples_multi = []
    for beta in range(1, 30000):
        _, _, amin_b, nu_halts = b_intrinsic(beta)
        halts = []
        for alpha in range(beta % 2, amin_b, 2):
            res, L, U = drainB_instrumented(alpha, beta, 0)
            if res is None:
                halts.append((alpha, L, U))
                if U > 0:
                    underflow_halts += 1
                else:
                    non_underflow_halts += 1
        fiber_sizes[len(halts)] += 1
        if len(halts) >= 2 and len(examples_multi) < 10:
            examples_multi.append((beta, halts))

    print(f"For beta in [1, 29999] (same-parity alpha % 2 == beta % 2):")
    for k in sorted(fiber_sizes):
        print(f"  |H(beta)| = {k}: {fiber_sizes[k]} values of beta ({100*fiber_sizes[k]/29999:.2f}%)")
    print(f"  Non-underflow halts (U=0): {non_underflow_halts}, Underflow halts (U>0): {underflow_halts}")
    print(f"  Examples with |H(beta)| >= 2: {examples_multi[:5]}")

    print("\n=== 3. Trajectory Era & Underflow Analysis up to 8,000 High-Level Steps ===")
    x, d = 0, 7
    underflow_steps = []
    boundary_misses = []
    turnarounds = 0
    cascades = 0
    for step in range(1, 8001):
        a = 2 * x
        if x == 0 and d % 2 == 1:
            x, d = (d - 1) // 2, 14
            continue
        if d % 2 == 1 and a >= d + 5:
            alpha, beta, delta, mode = a - d - 5, d + 3, 5, "cas_odd"
            cascades += 1
        elif d % 2 == 1:
            alpha, beta, delta, mode = d + 4 - a, a - 1, 3, "turn_odd"
            turnarounds += 1
        elif a >= d + 2:
            alpha, beta, delta, mode = a - d - 2, d + 2, 2, "cas_even"
            cascades += 1
        else:
            alpha, beta, delta, mode = d + 1 - a, a + 1, 0, "turn_even"
            turnarounds += 1

        res, L, U = drainB_instrumented(alpha, beta, delta)
        assert res is not None, f"HALTED AT STEP {step}!"
        ap, dp = res
        if U > 0:
            underflow_steps.append((step, mode, alpha, int(math.log(beta, 3)) if beta > 0 else 0, L, U))
        if alpha <= 20:
            # Check how close alpha came to any halting alpha for this exact beta!
            # Wait: for large beta, we can check the first few steps of evalA(alpha, beta-1, ...)
            boundary_misses.append((step, mode, alpha, L, U, (2 * beta - 1) % (3 ** (alpha + 2))))
        x, d = ap // 2, dp

    m_bits = (4 * x + d).bit_length()
    m_digits = int(m_bits * math.log10(2))
    print(f"Survived 8,000 high-level steps! Final mass ~ 10^{m_digits} ({m_bits} bits)")
    print(f"Cascades: {cascades}, Turnarounds: {turnarounds} (turnaround ratio = {turnarounds/(cascades+turnarounds):.6f}, theory log2(3/2) = {math.log2(1.5):.6f})")
    print(f"Total steps with underflow (U > 0) out of 8,000: {len(underflow_steps)}")
    for item in underflow_steps[:15]:
        print(f"  Underflow step: {item}")
    print(f"Total steps with alpha <= 20 out of 8,000: {len(boundary_misses)}")
    for item in boundary_misses[:15]:
        print(f"  Near-boundary step: {item}")


if __name__ == "__main__":
    main()
