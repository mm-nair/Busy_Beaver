import sys
from resetwalk import Walk, show
from sobcgen import STATES, text
from tickgen import TAIL, WALL

if __name__ == "__main__":
    prefix = sys.argv[1]
    report = int(sys.argv[2])
    left = "0" * 4 + prefix + "111011" + "1111" + "101110" + TAIL
    W = Walk(left, WALL, "0")
    seen = 0
    while True:
        r = W.step()
        if r:
            print("STOP", r, W.steps, show(W))
            break
        if W.peels:
            print("first peel at steps", W.steps, "ticks", W.extends // 12, show(W))
            break
        if W.zone == "R" and W.pos == len(W.right) - 1 and W.extends % 12 == 0 and W.extends // 12 != seen and STATES[W.state] == "B":
            seen = W.extends // 12
            if seen % report == 0:
                print(seen, show(W), flush=True)
