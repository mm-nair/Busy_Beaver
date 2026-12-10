import sys
from sobcgen import *
from tickgen import tick_lemmas, ZERO_ROT, TAIL, HEADER

if __name__ == "__main__":
    segs = [("lit", "111110111110" + "111011" + "1111"), ("blk", ZERO_ROT, "z"), ("lit", "101110" + TAIL)]
    used, body, start, target = tick_lemmas("event_fuel", segs, ["z", "k"])
    print("start", start[0], file=sys.stderr)
    print("end", target[0], file=sys.stderr)
    with open(sys.argv[1], "w") as f:
        f.write(HEADER.replace("import BusyBeaver.Basic\nimport BusyBeaver.Bridge\n", "import AccelDeepSearch.SobcTick\n").split("def machine")[0])
        for n, args in sorted(used.items()):
            f.write(chain_lemma(n.replace("chain", "evchain"), *args).replace("theorem chain", "theorem evchain") + "\n")
        f.write(body.replace(" chainL_", " evchainL_").replace(" chainR_", " evchainR_") + "\nend AccelDeepSearch.Sobc\n")
