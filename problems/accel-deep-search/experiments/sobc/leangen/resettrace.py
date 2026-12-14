import sys
from resetwalk import Walk
from sobcgen import STATES, text
from tickgen import WALL
from era2prefix import prefix

def runs(s):
    s = s.lstrip("0")
    return [len(x) for x in s.split("0")]

if __name__ == "__main__":
    r = int(sys.argv[1]); every = int(sys.argv[2])
    left = "0000" + prefix(r, 0) + "11101111111011101111111"
    W = Walk(left, WALL, "0")
    seen = 0
    last = None
    while True:
        res = W.step()
        if res or W.peels:
            print("end", res, W.extends // 12)
            break
        if W.zone == "R" and W.pos == len(W.right) - 1 and W.extends % 12 == 0 and W.extends // 12 != seen and STATES[W.state] == "B":
            seen = W.extends // 12
            rr = runs(text(W.left))
            key = tuple(rr[:-6])
            if key != last:
                print(seen, rr[:-4], flush=True)
                last = key
