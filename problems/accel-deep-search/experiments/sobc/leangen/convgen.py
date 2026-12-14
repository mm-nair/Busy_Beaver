import sys
from sobcgen import *
from tickgen import ZERO_ROT, TAIL, WALL, stop_after
from frontgen import front_sequence

fr, _ = front_sequence(16, 40)
LEFT = fr[17] + "1111" + ZERO_ROT * 24 + "101110" + TAIL


def part1():
    segs = [("lit", LEFT), ("blk", WALL, "k"), ("lit", "0")]
    t = Tape(segs, 2, 0, STATES.index("B"))
    try:
        run(t, stop_after(10 ** 6), max_steps=10 ** 7)
    except ChainFail as e:
        return e.events, e.used
    raise RuntimeError("part1 did not reach the wall")


if __name__ == "__main__":
    ev, used = part1()
    print([x[0] for x in ev])
    print(ev[-1][1][0][0][1][-40:], ev[-1][1][0][1], ev[-1][1][0][2], ev[-1][1][3])
    lem = macro_lemma("conv_part1_raw", ["k"], ev)
    with open(sys.argv[1], "w") as f:
        f.write("import AccelDeepSearch.SobcReset\n\nnamespace AccelDeepSearch.Sobc\n\nopen BusyBeaver SixState Turing\n\n")
        for n, args in sorted(used.items()):
            f.write(chain_lemma(n, *args).replace("theorem chain", "theorem cchain") + "\n")
        f.write("set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 200000 in\n" + lem.replace(" chainL_", " cchainL_").replace(" chainR_", " cchainR_") + "\nend AccelDeepSearch.Sobc\n")


def write_part2(path):
    from conv2 import part2
    ev2, u2, r, t = part2()
    lem = macro_lemma("conv_part2_raw", ["k"], ev2)
    with open(path, "w") as f:
        f.write("import AccelDeepSearch.SobcConv\n\nnamespace AccelDeepSearch.Sobc\n\nopen BusyBeaver SixState Turing\n\n")
        for n, args in sorted(u2.items()):
            f.write(chain_lemma(n, *args).replace("theorem chain", "theorem c2chain").replace("theorem carryR", "theorem c2carryR") + "\n")
        body = lem.replace(" chainL_", " c2chainL_").replace(" chainR_", " c2chainR_").replace(" carryR_", " c2carryR_")
        f.write("set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 200000 in\n" + body + "\nend AccelDeepSearch.Sobc\n")
    return r
