#!/usr/bin/env python3
"""
Standalone raw-TM cross-check for BB(6) m-1RB0LB_1RC0LA_1LB0RD (#318) and twin #140.

Verifies directly against the raw 6-state Turing machine:
  1. Exact 3-cycle state isomorphism (A -> C -> B -> A) between #318 and #140
     (identical transition table, differing only in starting state).
  2. Exact base-3 affine reflection laws for <B and <A on clean 5-separated stacks
     W | [a_0, ..., a_{m-1}] with macro-wall W = 11 (0111)^16 011111 (0111)^1 011111.
  3. Live raw-TM halting hazard on W | [30, 2, 1, 15] <B (halts on F1 in 164,486 steps).
  4. Live raw-TM wall-breaking hazard on W | [30, 7, 3, 15] <B (corrupts W in 297,834 steps).
"""

TM_318 = "1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---"
TM_140 = "1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---"
WALL_W = "11" + "0111" * 16 + "011111" + "0111" * 1 + "011111"


def parse_tm(spec: str):
    out = []
    for row in spec.split("_"):
        entry = []
        for k in (0, 3):
            tok = row[k : k + 3]
            if "-" in tok:
                entry.append(None)
            else:
                entry.append((int(tok[0]), 1 if tok[1] == "R" else -1, ord(tok[2]) - ord("A")))
        out.append(entry)
    return out


def encode_clean_stack(arr):
    """Encode W | [a_0, a_1, ..., a_{m-1}] as a bitstring."""
    return WALL_W + "011111".join("0111" * a for a in arr)


def run_raw_reflect(tm, bits: str, enter_state: str, max_steps: int = 10_000_000):
    """
    Place `bits` on indices 0..len(bits)-1 (infinite 0s on left), enter at len(bits)-1
    in `enter_state`, and run until head reaches len(bits) (right exit) or halts.
    """
    tape = {i: int(c) for i, c in enumerate(bits)}
    endp = len(bits)
    pos = endp - 1
    st = ord(enter_state) - ord("A")
    for step in range(1, max_steps + 1):
        if pos == endp:
            lo = min(i for i, v in tape.items() if v == 1)
            out_bits = "".join(str(tape.get(i, 0)) for i in range(lo, endp))
            return ("EXIT_R", step, chr(65 + st), out_bits)
        tr = tm[st][tape.get(pos, 0)]
        if tr is None:
            return ("HALT", step, chr(65 + st), pos)
        w, d, ns = tr
        tape[pos] = w
        pos += d
        st = ns
    return ("TIMEOUT", max_steps, chr(65 + st), pos)


def verify_twin_isomorphism():
    t318 = parse_tm(TM_318)
    t140 = parse_tm(TM_140)
    # 3-cycle A -> C, B -> A, C -> B (D, E, F fixed)
    perm = {0: 2, 1: 0, 2: 1, 3: 3, 4: 4, 5: 5}
    for st in range(6):
        for sym in (0, 1):
            tr1 = t318[st][sym]
            tr2 = t140[perm[st]][sym]
            if tr1 is None:
                assert tr2 is None
            else:
                assert (tr1[0], tr1[1], perm[tr1[2]]) == tr2
    print("  OK: #318 and #140 share an identical transition table under (A->C, B->A, C->B).")


def verify_all():
    tm = parse_tm(TM_318)
    verify_twin_isomorphism()

    # 1. Verify single <B affine laws on m = 1, 2, 3
    for arr, expected in [
        ([7], [24]),
        ([6, 8], [60, 6]),
        ([5, 10, 7], [167, 7, 5]),
    ]:
        bits = encode_clean_stack(arr)
        kind, steps, st_out, out_bits = run_raw_reflect(tm, bits, "B")
        assert kind == "EXIT_R" and st_out == "E", (arr, kind, st_out)
        exp_bits = encode_clean_stack(expected) + "01"
        assert out_bits == exp_bits, f"Mismatch on <B {arr}"
    print("  OK: Single <B base-3 affine laws match raw TM exactly for m = 1, 2, 3.")

    # 2. Verify single <A affine law on m = 2
    bits = encode_clean_stack([10, 8])
    kind, _, st_out, out_bits = run_raw_reflect(tm, bits, "A")
    assert kind == "EXIT_R" and st_out == "B", (kind, st_out)
    exp_bits = encode_clean_stack([134, 8, 6]) + "011"
    assert out_bits == exp_bits, "Mismatch on <A [10, 8]"
    print("  OK: Single <A layer-creation law matches raw TM exactly on [10, 8] -> [134, 8, 6].")

    # 3. Verify live raw-TM halting hazard on W | [30, 2, 1, 15] <B
    bits_halt = encode_clean_stack([30, 2, 1, 15])
    kind, steps, st_out, pos = run_raw_reflect(tm, bits_halt, "B")
    assert kind == "HALT" and st_out == "F", (kind, steps, st_out, pos)
    print(f"  OK: Live halting hazard confirmed: W | [30, 2, 1, 15] <B HALTS in {steps} raw steps (F1).")

    # 4. Verify live raw-TM wall-breaking hazard on W | [30, 7, 3, 15] <B
    bits_break = encode_clean_stack([30, 7, 3, 15])
    kind, steps, st_out, out_bits = run_raw_reflect(tm, bits_break, "B")
    assert kind == "EXIT_R" and not out_bits.startswith(WALL_W), (kind, steps)
    print(f"  OK: Live wall-breaking hazard confirmed: W | [30, 7, 3, 15] <B corrupts W in {steps} raw steps.")


if __name__ == "__main__":
    verify_all()
