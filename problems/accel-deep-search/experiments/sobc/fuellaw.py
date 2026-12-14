import sys
from wallsim import parse, raw_run, from_raw, recompress


def fuel(left):
    s = "".join(map(str, left))
    best = 0
    i = s.find("111110")
    while i != -1:
        j = i
        c = 0
        while s.startswith("111110", j):
            j += 6
            c += 1
        best = max(best, c)
        i = s.find("111110", j)
    return best


if __name__ == "__main__":
    tm = sys.argv[1]
    maxsteps = int(sys.argv[2])
    T = parse(tm)
    cells, head, st = raw_run(T, 200000)
    W = from_raw(T, cells, head, st, [1, 0, 1, 1, 1, 0])
    W.steps = 200000
    it = 0
    last = None
    while W.steps < maxsteps:
        if not W.step():
            print("HALT", W.steps, flush=True)
            break
        it += 1
        if it % 4096 == 0:
            W.absorb()
        if it % 100000 == 0:
            if W.k == 0 or len(W.left) + len(W.right) > 600:
                W = recompress(W)
            f = fuel(W.left)
            if f != last:
                print("steps", W.steps, "fuel", f, "k", W.k, "word", "".join(map(str, W.word)), flush=True)
                last = f
