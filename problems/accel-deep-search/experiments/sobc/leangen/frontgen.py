import sys
from sobcgen import *
from tickgen import tick_lemmas, run_case, ZERO_ROT, TAIL, HEADER

FRONT0 = "1011111111111011101011101010"


def front_sequence(pad, limit):
    fronts = [("0" * pad) + FRONT0]
    for i in range(limit):
        F = fronts[-1]
        segs = [("lit", F + "1111"), ("blk", ZERO_ROT, "z"), ("lit", "101110" + TAIL)]
        try:
            ev, used = run_case(segs)
        except RuntimeError as e:
            return fronts, str(e)
        end = ev[-1][1][0]
        lit0 = end[0][1]
        if not (end[1][1] == "111111101110" and end[2][1] == "111110" + TAIL and lit0.endswith("1110")):
            return fronts, "unexpected end %s" % (end,)
        Fn = lit0[:-4]
        if not Fn.startswith("0" * 8):
            Fn = "0" * 16 + Fn
        fronts.append(Fn)
    return fronts, "limit"


if __name__ == "__main__":
    fronts, why = front_sequence(int(sys.argv[1]), int(sys.argv[2]))
    for i, F in enumerate(fronts):
        s = F.lstrip("0")
        print(i, [len(x) for x in s.split("0")], len(F))
    print("stopped:", why)
