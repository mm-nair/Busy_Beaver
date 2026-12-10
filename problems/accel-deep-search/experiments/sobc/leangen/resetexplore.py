import sys
import sobcgen
from sobcgen import *
from tickgen import ZERO_ROT, TAIL, WALL

P = "0".join("1" * x for x in [1, 11, 3, 1, 3, 1, 1, 5, 3, 7, 3, 7]) + "0"


def explore(z, max_extends, report):
    segs = [["lit", cells("0" * 400 + P + "111011" + "1111" + ZERO_ROT * z + "101110" + TAIL)], ["blk", cells(WALL), "k"], ["lit", [0]]]
    t = Tape([tuple(s) for s in segs], 2, 0, STATES.index("B"))
    t.segs = segs
    count = {"e": 0}
    def stop(tape, why):
        count["e"] += 1
        if count["e"] % report == 0:
            print("extend", count["e"], summary(tape), flush=True)
        return count["e"] >= max_extends
    orig_run = sobcgen.run
    try:
        ev, used = run(t, stop, max_steps=10 ** 9)
        print("finished", ev[-1][0])
    except RuntimeError as e:
        print("stopped:", e)
        print(summary(t))


def summary(t):
    out = []
    for i, s in enumerate(t.segs):
        if s[0] == "lit":
            x = text(s[1])
            out.append(("*" if i == t.si else "") + (x if len(x) < 60 else x[:25] + ".." + x[-25:]))
        else:
            out.append("(%s)^%s" % (text(s[1]), s[2]))
    return " ".join(out) + " state " + STATES[t.state]


if __name__ == "__main__":
    explore(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
