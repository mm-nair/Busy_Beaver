import sys
from wallsim import parse, raw_run, from_raw


def expand(W):
    cells = list(W.left) + list(W.word) * W.k + list(W.right)
    head = W.idx if W.region == "L" else len(W.left) + W.P * W.k + W.idx
    while cells and cells[0] == 0 and head > 0:
        cells.pop(0)
        head -= 1
    while cells and cells[-1] == 0 and head < len(cells) - 1:
        cells.pop()
    return cells, head, W.state


def norm(cells, head, st):
    c = list(cells)
    while c and c[0] == 0 and head > 0:
        c.pop(0)
        head -= 1
    while c and c[-1] == 0 and head < len(c) - 1:
        c.pop()
    return c, head, st


tm = sys.argv[1]
warm = int(sys.argv[2])
word = [int(c) for c in sys.argv[3]]
checks = int(sys.argv[4])
gap = int(sys.argv[5])
T = parse(tm)
cells, head, st = raw_run(T, warm)
W = from_raw(T, cells, head, st, word)
W.steps = warm
ok = 0
it = 0
for c in range(checks):
    target = W.steps + gap
    while W.steps < target:
        W.step()
        it += 1
        if it % 512 == 0:
            W.absorb()
    got = expand(W)
    ref = norm(*raw_run(T, W.steps))
    if got != ref:
        print("MISMATCH at steps", W.steps, "k", W.k)
        sys.exit(1)
    ok += 1
print("OK", ok, "checkpoints match raw simulation up to step", W.steps, "wall k", W.k)
