import sys
from sobcgen import *

def stop_after(n):
    box = {"c": 0}
    def f(tape, why):
        box["c"] += 1
        return box["c"] == n
    return f

def make(win, word, post, records, name):
    t = Tape([("lit", win), ("blk", word, "k"), ("lit", post + "0")], 2, len(post), STATES.index("B"))
    ev, used = run(t, stop_after(records))
    return ev, used, macro_lemma(name, ["k"], ev)

if __name__ == "__main__":
    win, word, post, records, out = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5]
    ev, used, lem = make(win, word, post, records, "bounce_test2")
    print([e[0] for e in ev])
    print("end snapshot", ev[-1][1])
    with open(out, "w") as f:
        for n, args in used.items():
            f.write(chain_lemma(n, *args) + "\n")
        f.write(lem)
