import sys
from resetwalk import Walk, P
from sobcgen import STATES, text
from tickgen import ZERO_ROT, TAIL, WALL

left = "0" * 4 + P + "111011" + "1111" + "101110" + TAIL
W = Walk(left, WALL, "0")
types = {}
depths = {}
prev = text(W.left)
seen = 0
while True:
    r = W.step()
    if r or W.peels:
        break
    if W.zone == "R" and W.pos == len(W.right) - 1 and W.extends % 12 == 0 and W.extends // 12 != seen and STATES[W.state] == "B":
        seen = W.extends // 12
        cur = text(W.left)
        if len(cur) != len(prev):
            prev = cur
            continue
        i = 0
        while i < len(cur) and cur[i] == prev[i]:
            i += 1
        depth = len(cur) - i
        depths[depth] = depths.get(depth, 0) + 1
        prev = cur
print("ticks", seen)
for d in sorted(depths):
    print("changed suffix length", d, "count", depths[d])
