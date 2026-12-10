import sys
from wallsim import parse, raw_run
from segsim import SegTape


def norm(cells, head):
    c = list(cells)
    while c and c[0] == 0 and head > 0:
        c.pop(0)
        head -= 1
    while c and c[-1] == 0 and head < len(c) - 1:
        c.pop()
    return c, head


tm = sys.argv[1]
warm = int(sys.argv[2])
checks = int(sys.argv[3])
gap = int(sys.argv[4])
T = parse(tm)
cells, head, st = raw_run(T, warm)
S = SegTape(T, cells, head, st)
S.steps = warm
S.compress()
it = 0
for c in range(checks):
    target = S.steps + gap
    while S.steps < target:
        if not S.step():
            print("halted")
            sys.exit(1)
        it += 1
        if it % 3000 == 0:
            S.compress()
    got = S.expand() + (S.state,)
    rc, rh, rs = raw_run(T, S.steps)
    ref = norm(rc, rh) + (rs,)
    if got != ref:
        print("MISMATCH at steps", S.steps, "checkpoint", c, S.summary()[:300])
        sys.exit(1)
print("OK", checks, "checkpoints up to", S.steps, "segments:", S.summary()[:200])
