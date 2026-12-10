import sys
from sobcgen import *

WALL = "010111"
TAIL = "1111111"
ZERO_ROT = "101110111111"
SEVEN_ROT = "111011111110"


def digit_bits(v):
    x = (v + 4) % 8
    return x >> 2, (x >> 1) & 1, x & 1


def low_cells_from2(v):
    bc = (v - 2) % 4
    return "111%d1%d1110" % (bc >> 1, bc & 1)


def stop_after(n):
    box = {"c": 0}

    def f(tape, why):
        box["c"] += 1
        return box["c"] == n
    return f


def run_case(segs, records=12):
    t = Tape(segs + [("blk", WALL, "k"), ("lit", "0")], len(segs) + 1, 0, STATES.index("B"))
    return run(t, stop_after(records))


def split_end(snap, word, copies):
    segs, si, off, st = snap
    last = segs[-1][1]
    assert si == len(segs) - 1
    pieces = []
    pos = 0
    for _ in range(copies):
        assert last[pos:pos + len(word)] == word, (last, word)
        pieces.append(("lit", word))
        pos += len(word)
    pieces.append(("lit", last[pos:]))
    return segs[:-1] + pieces, len(segs) - 1 + copies, off - pos, st


def absorbed(snap, var, copies):
    segs, si, off, st = snap
    segs = list(segs)
    wall_index = len(segs) - 2 - copies
    w = segs[wall_index]
    segs[wall_index] = ("blk", w[1], f"({var} + {' + '.join(['1'] * copies)})")
    del segs[wall_index + 1:wall_index + 1 + copies]
    return segs, si - copies, off, st


def tick_lemmas(name, segs, variables):
    ev, used = run_case(segs)
    end = ev[-1][1]
    split = split_end(end, WALL, 2)
    ev[-1] = ("end", split, "on")
    raw = "set_option maxHeartbeats 4000000 in\n" + macro_lemma(name + "_raw", variables, ev)
    target = absorbed(split, "k", 2)
    binders = " ".join(f"({v} : ℕ)" for v in variables)
    final = f"""set_option maxHeartbeats 4000000 in
theorem {name} {binders} (l : ListBlank (Fin 2)) :
    {render(ev[0][1], 'on')} [target]⊢⁺
      {render(target, 'on')} := by
  have h := {name}_raw {' '.join(variables)} l
  rw [ListBlank.append_pow_succ, ListBlank.append_pow_succ]
  exact h
"""
    return used, raw + "\n" + final, ev[0][1], target


HEADER = """import BusyBeaver.Basic
import BusyBeaver.Bridge

namespace AccelDeepSearch.Sobc

open BusyBeaver SixState Turing

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"

abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

"""


def all_cases():
    out = []
    for low in (1, 2, 3):
        segs = [("lit", low_cells_from2(low) + TAIL)]
        out.append((f"tick_low{low}", segs, ["k"]))
    for u in range(1, 8):
        b, c, d = digit_bits(u)
        lit_u = "%d1%d111%d" % (b, c, d) + "1" + str(1 - d) + "1111"
        segs = [("lit", lit_u), ("blk", ZERO_ROT, "z"), ("lit", "101110" + TAIL)]
        out.append((f"tick_borrow{u}", segs, ["z", "k"]))
    return out


if __name__ == "__main__":
    chains_used = {}
    bodies = []
    for name, segs, variables in all_cases():
        used, text_, start, target = tick_lemmas(name, segs, variables)
        chains_used.update(used)
        bodies.append(text_)
        print(name, "start", start[0], "->", target[0], file=sys.stderr)
    with open(sys.argv[1], "w") as f:
        f.write(HEADER)
        for n, args in sorted(chains_used.items()):
            f.write(chain_lemma(n, *args) + "\n")
        for b in bodies:
            f.write(b + "\n")
        f.write("end AccelDeepSearch.Sobc\n")
