import sys
tape, st, head = open(sys.argv[1]).read().split()
st = int(st); head = int(head); steps = int(sys.argv[2])
best = (0, 0, "")
for w in ("10", "01"):
    i = 0
    while i < len(tape) - 1:
        if tape.startswith(w, i):
            j = i
            while tape.startswith(w, j):
                j += 2
            c = (j - i) // 2
            if c > best[0]:
                best = (c, i, w)
            i = j
        else:
            i += 1
c, i, w = best
margin = 6
c2 = c - 2 * margin
a = i + 2 * margin
L = tape[:a]
R = tape[a + 2 * c2:]
if head < a:
    zone, pos = 0, head
elif head >= a + 2 * c2:
    zone, pos = 2, head - (a + 2 * c2)
else:
    raise SystemExit("head inside wall")
if not R:
    R = "0"
print(L, c2, w, R, zone, pos, st, steps)
