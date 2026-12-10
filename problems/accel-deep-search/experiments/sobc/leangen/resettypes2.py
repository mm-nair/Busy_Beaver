import sys
from resetwalk import Walk
from sobcgen import STATES, text
from tickgen import WALL
from era2prefix import prefix

r = int(sys.argv[1]); maxticks = int(sys.argv[2])
left = "0000" + prefix(r, 0) + "11101111111011101111111"
W = Walk(left, WALL, "0")
depths = {}
prev = text(W.left)
seen = 0
first = {}
while True:
    res = W.step()
    if res or W.peels:
        break
    if W.zone == "R" and W.pos == len(W.right) - 1 and W.extends % 12 == 0 and W.extends // 12 != seen and STATES[W.state] == "B":
        seen = W.extends // 12
        cur = text(W.left)
        if len(cur) == len(prev):
            i = 0
            while i < len(cur) and cur[i] == prev[i]:
                i += 1
            d = len(cur) - i
            depths[d] = depths.get(d, 0) + 1
            first.setdefault(d, seen)
        prev = cur
        if seen >= maxticks:
            break
print("ticks", seen, "left len", len(prev))
for d in sorted(depths):
    print("depth", d, "count", depths[d], "first", first[d])
