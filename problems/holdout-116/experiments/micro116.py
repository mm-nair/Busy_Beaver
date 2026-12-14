import sys
sys.path.insert(0, '.')
from h116 import nxt

def micro(state):
    mode, a, b, c = state
    if a == 0:
        if b == 0:
            return ("emit", (mode, 2, 1, c), "zero00")
        if b == 1:
            if mode == 0:
                return ("halt", None, "halt01")
            return ("macro", (0, c + 2, 0, 0), "c1exit01")
        return ("same", (mode, 2, b - 2, c), "shift")
    if a == 1:
        r = evalS_like(mode, b, c)
        return r
    D = b - 2 * a
    if D >= 2:
        return ("macro", (mode, 2 * a + 2, b - 2 * a - 2, c), "double")
    if D == 1:
        if mode == 0:
            return ("halt", None, "halt")
        return ("macro", (0, 2 * a + c + 2, 0, 0), "c1edge1")
    if D == 0:
        return ("macro", (mode, 0, 4 * a + 3, c), "D0")
    if D == -1:
        if mode == 0:
            return ("macro", (0, 0, 4 * a + 5, 0), "Dm1")
        return ("macro", (0, 0, 4 * a + 2 * c + 3, 0), "c1Dm1")
    if D == -2:
        return ("macro", (mode, 0, 4 * a, c), "Dm2")
    if D == -3:
        if mode == 0:
            return ("macro", (0, 2 * a, 0, 0), "Dm3")
        return ("macro", (0, 0, 4 * a + 2 * c, 0), "c1Dm3")
    if b % 2 == 0:
        if b == 0:
            return ("same", (mode, a - 2, 4, c), "reflect0")
        return ("same", (mode, a - 2 - b // 2, 2 * b + 4, c), "reflect")
    if mode == 0:
        kp = a - (b + 3) // 2
        cc = b + 4
        if kp == 1: return ("macro", (1, 0, 0, cc), "push1")
        if kp == 2: return ("macro", (1, 0, 3, cc), "push2")
        if kp == 3: return ("macro", (1, 0, 4, cc), "push3")
        if kp == 4: return ("macro", (1, 2, 2, cc), "push4")
        if kp == 5: return ("macro", (1, 4, 0, cc), "push5")
        return ("same", (1, a - (b + 11) // 2, 4, cc), "push")
    return ("same", (0, a - (b + 5) // 2, 2 * b + 2 * c + 6, 0), "pop")

def evalS_like(mode, b, c):
    flag = mode == 1
    if b == 0:
        return ("macro", (1, 0, 4, c) if flag else (0, 0, 4, 0), "a1b0")
    r = b - 1
    if r == 0:
        return ("macro", (0, 0, 2 * (1 + c) + 5, 0) if flag else (0, 0, 9, 0), "a1r0")
    if r == 1:
        return ("macro", (1, 0, 7, c) if flag else (0, 0, 7, 0), "a1r1")
    if r == 2:
        return ("macro", (0, c + 4, 0, 0), "a1r2") if flag else ("halt", None, "a1halt")
    return ("macro", (mode, 4, r - 3, c), "a1big")

def tup(s):
    if s[0] == "C0":
        return (0, s[1], s[2], 0)
    return (1, s[1], s[2], s[3])

def run(steps):
    s = (0, 0, 3, 0)
    h = ("C0", 0, 3)
    from collections import Counter
    kinds = Counter()
    for t in range(steps):
        cur = s
        while True:
            kind, nx, tag = micro(cur)
            kinds[tag] += 1
            if kind == "halt":
                print("model halts at", t); return
            if kind in ("macro", "emit"):
                cur = nx
                break
            if nx[1] == 0 and tag != "shift":
                cur = (nx[0], 2, nx[2] - 2, nx[3])
                break
            cur = nx
        hn = nxt(h)
        if tup(hn) != cur:
            print("MISMATCH at", t, "from", s, "model", cur, "real", hn, "last tag", tag)
            return
        s = cur
        h = hn
    print("ok", steps, dict(kinds))

if __name__ == "__main__":
    run(int(sys.argv[1]))
