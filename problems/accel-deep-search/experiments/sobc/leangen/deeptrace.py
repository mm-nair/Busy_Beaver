import sys
from resetwalk import Walk
from sobcgen import STATES, text
from tickgen import WALL
from era2prefix import prefix

r = int(sys.argv[1]); cut = int(sys.argv[2])
left = "0000" + prefix(r, 0) + "11101111111011101111111"
W = Walk(left, WALL, "0")
prev = text(W.left); seen = 0; n = 0
while True:
    res = W.step()
    if res or W.peels:
        print("END", res, seen); break
    if W.zone == "R" and W.pos == len(W.right) - 1 and W.extends % 12 == 0 and W.extends // 12 != seen and STATES[W.state] == "B":
        seen = W.extends // 12
        cur = text(W.left)
        if len(cur) == len(prev):
            i = 0
            while i < len(cur) and cur[i] == prev[i]:
                i += 1
            if len(cur) - i > cut:
                n += 1
                top = cur[:len(cur) - cut].lstrip("0")
                print(n, seen, [len(x) for x in top.split("0")])
        prev = cur
