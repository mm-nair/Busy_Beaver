import sys
from sobcgen import TABLE, STATES, chain, cells, text
from tickgen import ZERO_ROT, TAIL, WALL

P = "0".join("1" * x for x in [1, 11, 3, 1, 3, 1, 1, 5, 3, 7, 3, 7]) + "0"


class Walk:
    def __init__(self, left, word, post):
        self.left = cells(left)
        self.word = cells(word)
        self.k = 0
        self.right = cells(post)
        self.zone = "R"
        self.pos = len(self.right) - 1
        self.state = STATES.index("B")
        self.steps = 0
        self.extends = 0
        self.peels = 0

    def absorb(self):
        w = len(self.word)
        while len(self.right) > w and self.right[:w] == self.word and not (self.zone == "R" and self.pos < w):
            self.right = self.right[w:]
            if self.zone == "R":
                self.pos -= w
            self.k += 1

    def step(self):
        if self.zone == "L":
            if self.pos < 0:
                self.left.insert(0, 0)
                self.pos = 0
            b = self.left[self.pos]
            tr = TABLE[(self.state, b)]
            if tr is None:
                return "halt"
            v, d, ns = tr
            self.left[self.pos] = v
            self.pos += d
            self.state = ns
            self.steps += 1
            if self.pos >= len(self.left):
                out = chain(self.state, self.word, 1)
                if out is None:
                    self.left.extend(self.word)
                    self.k -= 1
                    self.peels += 1
                    return None
                self.word = out
                self.zone = "R"
                self.pos = 0
                if not self.right:
                    self.right.append(0)
        else:
            if self.pos >= len(self.right):
                self.right.append(0)
            b = self.right[self.pos]
            tr = TABLE[(self.state, b)]
            if tr is None:
                return "halt"
            v, d, ns = tr
            self.right[self.pos] = v
            self.pos += d
            self.state = ns
            self.steps += 1
            if self.pos >= len(self.right):
                self.right.append(0)
                self.extends += 1
                if self.extends % 2 == 0:
                    self.absorb()
            if self.pos < 0:
                out = chain(self.state, self.word, -1)
                if out is None:
                    self.right[0:0] = list(self.word)
                    self.pos += len(self.word)
                    self.k -= 1
                    self.peels += 1
                    return None
                self.word = out
                self.zone = "L"
                self.pos = len(self.left) - 1
        return None


def show(W):
    s = text(W.left).lstrip("0")
    return (s if len(s) < 150 else s[:60] + "..." + s[-80:]) + " (%s)^k%+d " % (text(W.word), W.k) + (text(W.right) if len(W.right) < 80 else text(W.right)[:40] + ".." + text(W.right)[-30:])


if __name__ == "__main__" and len(sys.argv) > 4:
    z = int(sys.argv[1])
    left = "0" * 4 + P + "111011" + "1111" + ZERO_ROT * z + "101110" + TAIL
    W = Walk(left, WALL, "0")
    target = int(sys.argv[2])
    every = int(sys.argv[4])
    n = 0
    while True:
        r = W.step()
        n += 1
        if r:
            print("STOP", r, W.steps, show(W))
            break
        if W.steps >= target and n % every == 0:
            print(W.steps, "peels", W.peels, "zone", W.zone, STATES[W.state], show(W), flush=True)
        if W.steps > target + every * int(sys.argv[3]):
            break
    sys.exit(0)

if __name__ == "__main__":
    z = int(sys.argv[1])
    ticks = int(sys.argv[2])
    left = "0" * 4 + P + "111011" + "1111" + ZERO_ROT * z + "101110" + TAIL
    W = Walk(left, WALL, "0")
    seen = 0
    last = None
    while True:
        r = W.step()
        if r:
            print("STOP", r, "steps", W.steps, "extends", W.extends, "k+", W.k)
            print(text(W.left).lstrip("0"), "(%s)^k+%d" % (text(W.word), W.k), text(W.right))
            break
        if W.zone == "R" and W.pos == len(W.right) - 1 and W.extends % 12 == 0 and W.extends // 12 != seen and STATES[W.state] == "B":
            seen = W.extends // 12
            s = text(W.left).lstrip("0")
            if seen % int(sys.argv[3]) == 0:
                print(seen, "k+%d" % W.k, s[:len(s) - len(TAIL)], "| right", text(W.right), flush=True)
            if seen >= ticks:
                break
