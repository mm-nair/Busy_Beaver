#!/usr/bin/env python3
"""Exact raw Turing machine simulator and structural anatomy probe for BB(6) Holdout #183.

Machine: 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF
Source : bbchallenge BB6_holdouts_515.txt (0-indexed #183, 1-indexed line 184)
Halt   : (D, 1) -> ---
"""

from __future__ import annotations

import argparse
from collections import Counter
from typing import Dict, List, Tuple

CODE_183 = "1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF"
STATE_NAMES = "ABCDEF"

# table[state][sym] = (write_sym, move_dir, next_state) where next_state == -1 means HALT
TM_183: List[List[Tuple[int, int, int]]] = [
    [(1, +1, 1), (0, -1, 4)],  # A: 1RB 0LE
    [(1, +1, 2), (1, +1, 1)],  # B: 1RC 1RB
    [(1, +1, 3), (0, +1, 0)],  # C: 1RD 0RA
    [(0, +1, 4), (1, +1, -1)],  # D: 0RE ---  (HALT on D1)
    [(1, -1, 5), (1, -1, 0)],  # E: 1LF 1LA
    [(1, -1, 0), (1, -1, 5)],  # F: 1LA 1LF
]


def parse_bbchallenge(code: str) -> Tuple[List[List[Tuple[int, int, int]]], Tuple[int, int]]:
    parts = code.strip().split("_")
    table: List[List[Tuple[int, int, int]]] = []
    halt_pos = (-1, -1)
    for s, chunk in enumerate(parts):
        row = []
        for sym in (0, 1):
            tri = chunk[sym * 3 : (sym + 1) * 3]
            if tri == "---" or tri[2] == "Z":
                row.append((1, 1, -1))
                halt_pos = (s, sym)
            else:
                w = int(tri[0])
                d = 1 if tri[1] == "R" else -1
                nxt = ord(tri[2]) - ord("A")
                row.append((w, d, nxt))
        table.append(row)
    return table, halt_pos


def simulate_raw(max_steps: int = 200_000) -> Dict[str, object]:
    parsed, halt_pos = parse_bbchallenge(CODE_183)
    assert parsed == TM_183, "Hardcoded TM_183 must match parsed CODE_183"
    assert halt_pos == (3, 1), f"Expected halt at (D,1), got {halt_pos}"

    tape: Dict[int, int] = {}
    head = 0
    state = 0
    min_p = max_p = 0
    state_counts: Counter[str] = Counter()
    oo1_in_bcd = 0
    interior_0_a1_0 = 0
    edge_0_a1_0 = 0
    d_right_edge_only = True

    for step in range(1, max_steps + 1):
        state_counts[STATE_NAMES[state]] += 1
        sym = tape.get(head, 0)

        if state == 3 and any(p > head for p in tape):
            d_right_edge_only = False
        if state in (1, 2, 3):
            if sym == 0 and tape.get(head + 1, 0) == 0 and tape.get(head + 2, 0) == 1:
                oo1_in_bcd += 1
        if state == 0 and sym == 1 and tape.get(head - 1, 0) == 0 and tape.get(head + 1, 0) == 0:
            if any(p > head for p in tape):
                interior_0_a1_0 += 1
            else:
                edge_0_a1_0 += 1

        w, d, nxt = TM_183[state][sym]
        if nxt == -1:
            return {"halted": True, "step": step}
        if w == 1:
            tape[head] = 1
        elif head in tape:
            del tape[head]
        head += d
        if head < min_p:
            min_p = head
        if head > max_p:
            max_p = head
        state = nxt

    return {
        "halted": False,
        "steps": max_steps,
        "width": max_p - min_p + 1,
        "ones": sum(tape.values()),
        "state_counts": dict(state_counts),
        "oo1_in_bcd": oo1_in_bcd,
        "interior_0_a1_0": interior_0_a1_0,
        "edge_0_a1_0": edge_0_a1_0,
        "d_right_edge_only": d_right_edge_only,
    }


def main() -> None:
    from resource_guard import enforce_limits
    enforce_limits(512)
    p = argparse.ArgumentParser()
    p.add_argument("--steps", type=int, default=200_000)
    p.add_argument("--verify", action="store_true", help="Run fast deterministic assertions for verify.sh")
    args = p.parse_args()

    steps = 50_000 if args.verify else args.steps
    res = simulate_raw(max_steps=steps)
    assert not res["halted"], f"Unexpected halt at {res}"
    assert res["oo1_in_bcd"] == 0, "Expected 0 occurrences of '001' ahead of B/C/D"
    assert res["interior_0_a1_0"] == 0, "Expected 0 interior occurrences of 0 [A:1] 0"
    assert res["d_right_edge_only"], "Expected all D-visits at right edge of tape"
    if not args.verify:
        print(f"Holdout #183 ({CODE_183}) verified for {steps:,} steps:")
        for k, v in res.items():
            print(f"  {k}: {v}")


if __name__ == "__main__":
    main()
