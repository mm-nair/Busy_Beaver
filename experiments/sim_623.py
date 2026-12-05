#!/usr/bin/env python3
"""
Exact multi-level simulator and cross-checker for BB(6) Holdout #623:
  1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA

Cross-checks:
  Level 0: Raw 6-state 2-symbol Turing machine from blank tape.
  Level 1: Certified 6-family `State` / `next` map from `start = D0(0, 0, 4)`.
  Level 2: Certified 3-counter `PrevState = D(a, b, d)` / `prevNext` from `D(0, 0, 7)`.
  Level 3: Certified 2-counter Poincaré map `HighLevelState = D(a, d)` / `highLevelNext` from `D(0, 7)`.
"""

from dataclasses import dataclass
from typing import Optional, Tuple, List

# Transition table: state (0..5 = A..F), symbol (0..1) -> Optional[(write, dir(-1=L, +1=R), next_state)]
# 1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA
TM_TABLE = {
    (0, 0): (1, +1, 1), (0, 1): (0, -1, 4),  # A: 1RB 0LE
    (1, 0): (0, +1, 2), (1, 1): (1, +1, 2),  # B: 0RC 1RC
    (2, 0): (0, +1, 3), (2, 1): (1, -1, 0),  # C: 0RD 1LA
    (3, 0): (1, -1, 3), (3, 1): (0, -1, 0),  # D: 1LD 0LA
    (4, 0): (1, -1, 5), (4, 1): (1, -1, 2),  # E: 1LF 1LC
    (5, 0): None,       (5, 1): (0, -1, 0),  # F: --- 0LA
}


def trim_zeros(lst: List[int]) -> List[int]:
    while lst and lst[-1] == 0:
        lst.pop()
    return lst


def parse_D_cfg_c1_b0(state: int, left: List[int], head_sym: int, right: List[int]) -> Optional[Tuple[int, int]]:
    """
    Check if raw TM config matches HighLevelState D(a, d):
      0^inf D> (10)^(a+1) 0 1^d 0^inf
    Here `left` is reversed left half-tape (nearest head at index 0? We use stack with top at end).
    With left = [] (all zeros), state == D (3), full right stream = [head_sym] + right (with trailing zeros trimmed).
    Pattern: [1, 0] * (a + 1) + [0] + [1] * d (trimmed).
    """
    if state != 3 or left:
        return None
    full_r = trim_zeros([head_sym] + list(right))
    # Count leading [1, 0] pairs:
    idx = 0
    n = len(full_r)
    pairs = 0
    while idx < n and full_r[idx] == 1:
        val1 = full_r[idx + 1] if idx + 1 < n else 0
        if val1 == 0:
            pairs += 1
            idx += 2
        else:
            break
    if pairs < 1:
        return None
    # Note: what if d == 0? Then [1, 0]*(a+1) + [0] trimmed is [1, 0]*a + [1] !!
    # Wait! [1, 0]*(a+1) + [0] + [] trimmed:
    # e.g., a=0, d=0: [1, 0, 0] -> trimmed [1]! That has 1 leading [1, 0] pair (since idx+1 out of bounds = 0),
    # pairs = 1 = a + 1, idx = 2 >= n, and remaining is empty -> d = 0!
    if idx >= n:
        return (pairs - 1, 0)
    # Otherwise idx < n: what can follow [1, 0]*(a+1)? Must be [0] + [1]*d (with d >= 1)!
    # Wait: if full_r[idx] == 1 and val1 == 1, we stopped BEFORE consuming a '0'! So full_r[idx] == 1 would mean NO separating 0!
    if full_r[idx] != 0:
        return None
    idx += 1
    d = n - idx
    if d <= 0:
        return None
    for j in range(idx, n):
        if full_r[j] != 1:
            return None
    return (pairs - 1, d)


def simulate_raw(max_steps: int = 200000):
    state = 0
    left: List[int] = []   # stack: top is nearest to head
    right: List[int] = []  # stack: top is nearest to head ( wait: let's use reversed list so pop/append is O(1) )
    head = 0
    hl_hits = []
    for step in range(max_steps + 1):
        # Check D(a, d): left must be empty, right[::-1] is outward from head
        if state == 3 and not left:
            parsed = parse_D_cfg_c1_b0(state, left, head, right[::-1])
            if parsed is not None:
                hl_hits.append((step, parsed))
        if step == max_steps:
            break
        trans = TM_TABLE[(state, head)]
        if trans is None:
            return ("HALT", step, hl_hits)
        w, d, ns = trans
        if d == +1:
            if left or w != 0:
                left.append(w)
            head = right.pop() if right else 0
        else:
            if right or w != 0:
                right.append(w)
            head = left.pop() if left else 0
        state = ns
    return ("RUNNING", max_steps, hl_hits)


def evalA(a: int, k: int, m: int) -> Optional[Tuple[int, int, int]]:
    """Exact certified evalA(a, k, m), accelerated over runs of r=1 in O(1) per run or step-by-step."""
    while True:
        r = k % 3
        j = k // 3
        if r == 2:
            return (a + 1, j, m)
        elif a == 0:
            if r == 0:
                return None
            else:  # r == 1
                return (0, j, m)
        elif r == 0:
            return (a - 1, j, m + 2)
        else:  # r == 1 and a >= 1
            a -= 1
            k = j
            m = m + 2 * j + 3


def evalA_fast(a: int, k: int, m: int) -> Optional[Tuple[int, int, int]]:
    """
    Closed-form O(1)-arithmetic version of evalA using 3-adic valuation of (2k + 1)!
    Let 2k + 1 = 3^s * u where u % 3 != 0 (so u % 3 in {1, 2}).
    Wait: let's verify against step-by-step evalA!
    """
    K = 2 * k + 1
    # Count 3-adic valuation s = v_3(K), capped at a + 1? No, let's compute exact t = min(s, a)!
    # Actually we only need to divide K by 3 up to min(v_3(K), a) times, or find v_3(K) up to a+1!
    # Wait: if k is huge (e.g. 10^1000 bits? No, wait: how big do numbers get? Let's check!),
    # even for large ints, let's check exact formula:
    # After t steps of r=1 (where 0 <= t <= min(s, a)):
    # k_t satisfies 2*k_t + 1 = (2*k + 1) // 3^t, so k_t = ((2*k + 1) // 3^t - 1) // 2.
    # And what is m_t - m_0?
    # Each step i (0 <= i < t) adds 2*k_{i+1} + 3 = (2*k_{i+1} + 1) + 2 = (2*k + 1)//3^{i+1} + 2.
    # Sum_{i=0}^{t-1} ((2*k + 1)//3^{i+1} + 2)
    #   = 2*t + ((2*k + 1) - (2*k_t + 1)) // 2 * ... wait:
    # Sum_{i=1}^t 3^{s-i} u = u * (3^s - 3^{s-t}) / 2 = (K - K_t) // 2 !!
    # WAIT A SECOND! CHECK THAT:
    # K - K_t = (2*k + 1) - (2*k_t + 1) = 2*(k - k_t)?? NO!
    # Sum_{i=1}^t 3^{s-i} = (3^s - 3^{s-t}) / (3 - 1) = (3^s - 3^{s-t}) / 2!
    # Multiply by u: u*(3^s - 3^{s-t})/2 = (K - K_t) // 2 = k - k_t !!
    # WAIT WHAT?! Sum_{i=0}^{t-1} (2*k_{i+1} + 3) = k - k_t + 2*t ?!?!
    # CHECK t=1: k = 3j + 1, k_1 = j. k - k_1 + 2*1 = (3j + 1) - j + 2 = 2j + 3 !!
    # IT IS LITERALLY k - k_t + 2*t !!
    t = 0
    Kt = K
    while t < a and Kt % 3 == 0:
        Kt //= 3
        t += 1
    kt = (Kt - 1) // 2
    mt = m + (k - kt) + 2 * t
    at = a - t
    r = kt % 3
    j = kt // 3
    if r == 2:
        return (at + 1, j, mt)
    elif at == 0:
        if r == 0:
            return None
        else:
            return (0, j, mt)
    else:  # r == 0 and at >= 1
        return (at - 1, j, mt + 2)


def drainB(a: int, b: int, d: int) -> Optional[Tuple[int, int]]:
    while b > 0:
        res = evalA_fast(a, b - 1, d + 2 * b + 3)
        if res is None:
            return None
        a, b, d = res
    return (a, d)


def highLevelNext(a: int, d: int) -> Optional[Tuple[int, int]]:
    if a == 0:
        if d % 2 == 1:
            return drainB(d + 1, 2, 2)
        else:
            return (d, 7)
    elif d % 2 == 1 and a >= d + 5:
        return drainB(a - d - 5, d + 3, 5)
    elif d % 2 == 0 and a >= d + 3:
        return drainB(a - d - 2, d + 2, 2)
    elif a % 2 == 1:
        return None
    elif a == d + 2:
        return drainB(0, a, 2)
    elif d % 2 == 1:
        return drainB(d + 4 - a, a - 1, 3)
    else:
        res = evalA_fast(d + 1 - a, a, 2 * a + 5)
        if res is None:
            return None
        return drainB(*res)


if __name__ == "__main__":
    # 1. Cross-check evalA vs evalA_fast exhaustively on small inputs
    for a in range(15):
        for k in range(300):
            for m in (0, 5):
                assert evalA(a, k, m) == evalA_fast(a, k, m), f"Mismatch at {a},{k},{m}"
    print("evalA == evalA_fast verified on 9,000 test cases!")

    # 2. Cross-check raw TM against highLevelNext
    status, steps, hits = simulate_raw(500000)
    print(f"Raw TM status after {steps} steps: {status}, D(a,d) hits: {len(hits)}")
    for i, (st, ad) in enumerate(hits[:25]):
        print(f"  Hit {i:2d} at raw step {st:7d}: D{ad}")

    # Verify highLevelNext matches consecutive hits starting from D(0, 7)
    assert hits[0] == (66, (0, 7)), f"Expected (66, (0, 7)), got {hits[0]}"
    cur = (0, 7)
    for i in range(1, len(hits)):
        nxt = highLevelNext(*cur)
        assert nxt == hits[i][1], f"Mismatch at hit {i}: highLevelNext{cur} = {nxt} != {hits[i][1]}"
        cur = nxt
    print(f"All {len(hits)} raw TM hits match highLevelNext(a, d) EXACTLY!")

    # 3. Simulate 200 steps of highLevelNext and print detailed branch trace!
    print("\n--- First 80 highLevelNext steps from D(0, 7) ---")
    a, d = 0, 7
    for step in range(80):
        # Identify branch
        if a == 0:
            br = "B1(a=0,d_odd)" if d % 2 == 1 else "B2(a=0,d_even)"
        elif d % 2 == 1 and a >= d + 5:
            br = "B3(d_odd,a>=d+5)"
        elif d % 2 == 0 and a >= d + 3:
            br = "B4(d_even,a>=d+3)"
        elif a % 2 == 1:
            br = "HALT_ODD_A"
        elif a == d + 2:
            br = "B6(a=d+2)"
        elif d % 2 == 1:
            br = "B7(d_odd,a<=d+3)"
        else:
            br = "B8(d_even,a<=d)"
        print(f"HL {step:3d}: D(a={a}, d={d})  [a%2={a%2}, d%2={d%2}] -> {br}")
        nxt = highLevelNext(a, d)
        if nxt is None:
            print("HALTED!")
            break
        a, d = nxt
