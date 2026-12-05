#!/usr/bin/env python3
"""Reproducible generator and verifier for the 22-state guarded two-DFA certificate
establishing the exact halting and acceleration equivalence between BB(6) Holdout #623
(`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`) and Sibling Holdout #568
(`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`).

Derived by congruence-closure minimization from busycoq's 74-state `TM106.delta`
(`verify/Eqv_RegularPairs.v`), extended to cover all `D_cfg a b c d` (`c < 2`)
configurations simultaneously with `init []`.
"""

from __future__ import annotations

DL: list[tuple[int, int]] = [
    (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (2, 10), (11, 9), (6, 12),
    (8, 8), (13, 14), (15, 16), (8, 8), (6, 12), (8, 8), (8, 17), (11, 9),
    (18, 19), (11, 9), (11, 9), (6, 20), (15, 21), (18, 19),
]

DR: list[tuple[int, int]] = [
    (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (4, 12), (13, 7),
    (14, 14), (15, 16), (17, 18), (19, 14), (15, 16), (4, 5), (14, 14), (17, 18),
    (4, 8), (14, 14), (20, 21), (17, 5), (17, 18), (14, 14),
]

TM568_STR = "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC"
TM623_STR = "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA"


def parse_tm(tm_str: str) -> dict[tuple[int, int], tuple[int, int, int] | None]:
    tm: dict[tuple[int, int], tuple[int, int, int] | None] = {}
    for qi, part in enumerate(tm_str.split("_")):
        for s in (0, 1):
            tok = part[3 * s : 3 * s + 3]
            if tok == "---":
                tm[(qi, s)] = None
            else:
                tm[(qi, s)] = (int(tok[0]), -1 if tok[1] == "L" else 1, ord(tok[2]) - ord("A"))
    return tm


def read_list(d: list[tuple[int, int]], lst: list[int]) -> int:
    st = 0
    for x in reversed(lst):
        st = d[st][x]
    return st


def tuple_index(p: int, q: int, a: int, r: int) -> int:
    # p in Fin 22, q in Fin 6, a in Fin 2, r in Fin 22
    return ((p * 6 + q) * 2 + a) * 22 + r


def main() -> None:
    tm568 = parse_tm(TM568_STR)
    tm623 = parse_tm(TM623_STR)
    nL, nR = len(DL), len(DR)
    assert nL == 22 and nR == 22

    # Inductive right-DFA state sets for D_cfg(a, b, c, d) with c in {0, 1}:
    # D_cfg(a, b, c, d) has L = [], head_state = D (3), and full right word
    # [1, 0]^a ++ [1, 1, 0]^b ++ [0]^c ++ [1]^d ++ [0] (whose head is the scanned cell
    # and tail is the right half-tape).
    # Equivalently, before splitting head/tail, let w = [1, 0]^a ++ [1, 1, 0]^b ++ [0]^c ++ [1]^d.
    # If w == [], head = 0 and R = []; readBlank dR R = 0.
    # If w == x :: rest, head = x and R = rest.
    s1 = {0, 1, 3, 7}
    assert 0 in s1 and all(DR[q][1] in s1 for q in s1)
    s0 = s1 | {DR[q][0] for q in s1}
    s110 = {0, 1, 2, 3, 6, 7, 11, 13, 16}
    assert s0 <= s110 and all(DR[DR[DR[q][0]][1]][1] in s110 for q in s110)
    s10 = {0, 1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 16, 18}
    assert s110 <= s10 and all(DR[DR[q][0]][1] in s10 for q in s10)

    # Every D_cfg(a, b, c, d) with c < 2 has L = 0, s = D (3), and:
    # - w = []: (p=0, q=3, a=0, r=0)
    # - w = 0 :: [1]^d (when a=0, b=0, c=1): (p=0, q=3, a=0, r in s1)
    # - w = 1 :: [1]^(d-1) (when a=0, b=0, c=0, d>=1): (p=0, q=3, a=1, r in s1)
    # - w = 1 :: 1 :: 0 :: rest (when a=0, b>=1): rest in s110, so tail = 1 :: 0 :: rest -> r = DR[DR[u][0]][1] for u in s110, head = 1
    # - w = 1 :: 0 :: rest (when a>=1): rest in s10, so tail = 0 :: rest -> r = DR[u][0] for u in s10, head = 1
    seeds: set[tuple[int, int, int, int]] = {(0, 0, 0, 0)}  # (p, q, a, r)
    for r in s1:
        seeds.add((0, 3, 0, r))
        seeds.add((0, 3, 1, r))
    for u in s110:
        seeds.add((0, 3, 1, DR[DR[u][0]][1]))
    for u in s10:
        seeds.add((0, 3, 1, DR[u][0]))

    seen: set[tuple[int, int, int, int]] = set()
    todo = list(seeds)
    while todo:
        p, q, a, r = todo.pop()
        if (p, q, a, r) in seen:
            continue
        seen.add((p, q, a, r))
        for tm in (tm568, tm623):
            tr = tm[(q, a)]
            if tr is None:
                continue
            w, dir_, q2 = tr
            if dir_ == -1:
                r2 = DR[r][w]
                for p2 in range(nL):
                    for a2 in (0, 1):
                        if DL[p2][a2] == p:
                            todo.append((p2, q2, a2, r2))
            else:
                p2 = DL[p][w]
                for r2 in range(nR):
                    for a2 in (0, 1):
                        if DR[r2][a2] == r:
                            todo.append((p2, q2, a2, r2))

    f1_left = {p for (p, q, a, r) in seen if q == 5 and a == 1}
    bad = [p2 for p2 in range(nL) if DL[p2][1] in f1_left]
    assert not bad, f"Unexpected bad left states: {bad}"

    mask = 0
    for (p, q, a, r) in seen:
        mask |= 1 << tuple_index(p, q, a, r)

    print(f"|seeds| = {len(seeds)}, |seen| = {len(seen)}, f1_left = {sorted(f1_left)}")
    print(f"accMask hex length = {len(hex(mask)) - 2}")
    print(f"HEX={hex(mask)}")


if __name__ == "__main__":
    main()
