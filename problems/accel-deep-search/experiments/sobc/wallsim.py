import sys


def parse(s):
    T = {}
    for i, grp in enumerate(s.split("_")):
        for b in range(2):
            t = grp[3 * b:3 * b + 3]
            T[(i, b)] = None if t[2] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return T


class WallTape:
    def __init__(self, T, left, word, k, right, region, idx, state):
        self.T = T
        self.left = left
        self.word = list(word)
        self.k = k
        self.right = right
        self.region = region
        self.idx = idx
        self.state = state
        self.steps = 0
        self.P = len(word)

    def cell_get(self):
        if self.region == "L":
            return self.left[self.idx]
        return self.right[self.idx]

    def cell_set(self, v):
        if self.region == "L":
            self.left[self.idx] = v
        else:
            self.right[self.idx] = v

    def chain(self, direction):
        w = list(self.word)
        st = self.state
        pos = 0 if direction == 1 else self.P - 1
        n = 0
        while 0 <= pos < self.P:
            tr = self.T[(st, w[pos])]
            if tr is None:
                return None
            v, d, ns = tr
            w[pos] = v
            pos += d
            st = ns
            n += 1
            if n > 10000:
                return None
        exit_dir = 1 if pos >= self.P else -1
        if exit_dir != direction or st != self.state:
            return None
        return w, n

    def peel_left(self):
        self.left.extend(self.word)
        self.k -= 1

    def peel_right(self):
        self.right[0:0] = list(self.word)
        self.k -= 1

    def absorb(self):
        P = self.P
        while len(self.right) >= P + 1 and self.right[:P] == self.word and not (self.region == "R" and self.idx < P):
            del self.right[:P]
            self.k += 1
            if self.region == "R":
                self.idx -= P
        while len(self.left) >= P and self.left[-P:] == self.word and not (self.region == "L" and self.idx >= len(self.left) - P):
            del self.left[-P:]
            self.k += 1

    def enter_wall(self, direction):
        if self.k == 0:
            if direction == 1:
                self.region, self.idx = "R", 0
                if not self.right:
                    self.right.append(0)
            else:
                self.region, self.idx = "L", len(self.left) - 1
                if self.idx < 0:
                    self.left.insert(0, 0)
                    self.idx = 0
            return
        c = self.chain(direction)
        if c is not None:
            w, n = c
            self.word = w
            self.steps += n * self.k
            if direction == 1:
                self.region, self.idx = "R", 0
                if not self.right:
                    self.right.append(0)
            else:
                self.region, self.idx = "L", len(self.left) - 1
                if self.idx < 0:
                    self.left.insert(0, 0)
                    self.idx = 0
            return
        if direction == 1:
            self.peel_left()
            self.region, self.idx = "L", len(self.left) - self.P
        else:
            self.peel_right()
            self.region, self.idx = "R", self.P - 1

    def step(self):
        b = self.cell_get()
        tr = self.T[(self.state, b)]
        if tr is None:
            return False
        v, d, ns = tr
        self.cell_set(v)
        self.state = ns
        self.steps += 1
        self.idx += d
        if self.region == "L":
            if self.idx < 0:
                self.left.insert(0, 0)
                self.idx = 0
            elif self.idx >= len(self.left):
                self.enter_wall(1)
        else:
            if self.idx >= len(self.right):
                self.right.append(0)
            elif self.idx < 0:
                self.enter_wall(-1)
        return True


def from_raw(T, cells, head, state, word, k_min=8):
    P = len(word)
    best = None
    i = 0
    while i + P <= len(cells):
        j = i
        while j + P <= len(cells) and cells[j:j + P] == word:
            j += P
        c = (j - i) // P
        if c >= k_min and (best is None or c > best[1]):
            best = (i, c)
        i = j if c else i + 1
    s, c = best
    if s <= head < s + P * c:
        c = (head - s) // P
    left = cells[:s]
    right = cells[s + P * c:]
    if head < s:
        region, idx = "L", head
    elif head >= s + P * c:
        region, idx = "R", head - (s + P * c)
    else:
        raise ValueError("head inside wall")
    return WallTape(T, left, word, c, right, region, idx, state)


def raw_run(T, N):
    tape = {}
    pos = 0
    st = 0
    for n in range(N):
        tr = T[(st, tape.get(pos, 0))]
        if tr is None:
            return None
        v, d, ns = tr
        tape[pos] = v
        pos += d
        st = ns
    lo = min(min(tape), pos)
    hi = max(max(tape), pos)
    cells = [tape.get(p, 0) for p in range(lo, hi + 1)]
    return cells, pos - lo, st


if __name__ == "__main__":
    tm = sys.argv[1]
    warm = int(sys.argv[2])
    word = [int(c) for c in sys.argv[3]]
    maxsteps = int(sys.argv[4])
    rep = int(sys.argv[5])
    T = parse(tm)
    cells, head, st = raw_run(T, warm)
    W = from_raw(T, cells, head, st, word)
    W.steps = warm
    it = 0
    while W.steps < maxsteps:
        if not W.step():
            print("HALT steps", W.steps, "state", W.state, "k", W.k, "left", len(W.left), "right", len(W.right), flush=True)
            sys.exit(0)
        it += 1
        if it % 4096 == 0:
            W.absorb()
        if it % rep == 0:
            print("steps", W.steps, "k", W.k, "|left|", len(W.left), "|right|", len(W.right), "word", "".join(map(str, W.word)), flush=True)
    print("no halt up to", W.steps)


def from_file(T, path, word):
    with open(path) as f:
        head, st = map(int, f.readline().split()[:2])
        cells = [int(c) for c in f.readline().strip()]
    return from_raw(T, cells, head, st, word, k_min=2)


def expand_cells(W):
    cells = list(W.left) + list(W.word) * W.k + list(W.right)
    head = W.idx if W.region == "L" else len(W.left) + W.P * W.k + W.idx
    return cells, head


def best_wall(cells, head, maxp=12, k_min=4):
    best = None
    n = len(cells)
    for p in range(2, maxp + 1):
        i = 0
        while i + p <= n:
            j = i + p
            while j + p <= n and cells[j:j + p] == cells[i:i + p]:
                j += p
            c = (j - i) // p
            if c >= k_min:
                s, cc = i, c
                if s <= head < s + p * cc:
                    cc = (head - s) // p
                if cc >= k_min and (best is None or p * cc > best[1] * len(best[2])):
                    best = (s, cc, cells[s:s + p])
                i = j
            else:
                i += 1
    return best


def recompress(W):
    cells, head = expand_cells(W)
    if W.k > 0 and len(cells) > 200000:
        return W
    b = best_wall(cells, head)
    if b is None:
        return W
    s, c, word = b
    P = len(word)
    left = cells[:s]
    right = cells[s + P * c:]
    if head < s:
        region, idx = "L", head
    else:
        region, idx = "R", head - (s + P * c)
    N = WallTape(W.T, left, word, c, right, region, idx, W.state)
    N.steps = W.steps
    return N
