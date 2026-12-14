import re
from sobcgen import *
from convgen import part1
from tickgen import TAIL, WALL

def chunk(v):
    x = (v + 4) % 8; b, c, d = x >> 2, (x >> 1) & 1, x & 1
    return "111%d1%d111%d1%d" % (b, c, d, 1 - d)

def std_match(t):
    if STATES[t.state] != "B" or t.si != len(t.segs) - 1:
        return None
    if t.segs[-2][0] != "blk":
        return None
    x = "1" + text(t.segs[-1][1])
    m = re.fullmatch(r"111011((?:111011111110)*)1110111110" + TAIL + r"((?:010111)*)0", x)
    if not m or t.off != len(t.segs[-1][1]) - 1:
        return None
    return len(m.group(1)) // 12, len(m.group(2)) // 6

WINDOW = 40


def part2(limit=5000):
    ev, used = part1()
    segs, j, _, st = ev[-1][1]
    L1 = segs[0][1]; post = segs[2][1]
    segs2 = [("lit", L1[-WINDOW:]), ("lit", "1"), ("blk", "110101", "(k + 2)"), ("lit", "11010" + post)]
    t = Tape(segs2, 1, 0, STATES.index(st))
    found = {}
    def stop(tape, why):
        r = std_match(tape)
        if r:
            found["r"] = r
            return True
        return False
    ev2, u2 = run(t, stop, max_steps=10 ** 8, allow_peel=True)
    return ev2, u2, found["r"], t

if __name__ == "__main__":
    ev2, u2, r, t = part2()
    print("standard at", r, [(x[0], text(x[1])[-30:], x[2] if x[0] == "blk" else "") for x in t.segs])
