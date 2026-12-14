import sys
from resetwalk import Walk, show
from sobcgen import STATES, text
from tickgen import TAIL, WALL

def prefix(r):
    runs=[5,7,7,7,5,3,1]+[1,9]*r+[1,5,1,1]
    return "0".join("1"*x for x in runs)+"0"

def run(pre, limit):
    left = "0" * 4 + pre + "111011" + "1111" + "101110" + TAIL
    W = Walk(left, WALL, "0")
    while W.steps < limit:
        r = W.step()
        if r:
            return ("STOP", r, W.extends // 12, show(W))
        if W.peels:
            s = text(W.left).lstrip("0")
            return ("peel", W.extends // 12, len(s), s)
    return ("limit", W.extends // 12)

if __name__ == "__main__":
    for r in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        res = run(prefix(r), int(sys.argv[3]))
        print(r, res[:3], res[3][:200] if len(res) > 3 else "", flush=True)
