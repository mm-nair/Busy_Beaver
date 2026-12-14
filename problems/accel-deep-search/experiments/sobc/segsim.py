import sys
from wallsim import parse


class SegTape:
    def __init__(self, T, cells, head, state):
        self.T = T
        self.segs = [["E", list(cells)]]
        self.si = 0
        self.off = head
        self.state = state
        self.steps = 0

    def chain(self, word, direction):
        w = list(word)
        st = self.state
        P = len(w)
        pos = 0 if direction == 1 else P - 1
        n = 0
        while 0 <= pos < P:
            tr = self.T[(st, w[pos])]
            if tr is None:
                return None
            v, d, ns = tr
            w[pos] = v
            pos += d
            st = ns
            n += 1
            if n > 5000:
                return None
        if (1 if pos >= P else -1) != direction or st != self.state:
            return None
        return w, n

    def move_out(self, direction):
        j = self.si + direction
        while True:
            if j < 0:
                self.segs.insert(0, ["E", [0]])
                self.si, self.off = 0, 0
                break
            if j >= len(self.segs):
                self.segs.append(["E", [0]])
                self.si, self.off = len(self.segs) - 1, 0
                break
            seg = self.segs[j]
            if seg[0] == "E":
                self.si = j
                self.off = 0 if direction == 1 else len(seg[1]) - 1
                break
            c = self.chain(seg[1], direction)
            if c is not None:
                seg[1] = c[0]
                self.steps += c[1] * seg[2]
                j += direction
                continue
            word = list(seg[1])
            seg[2] -= 1
            piece = ["E", word]
            if direction == 1:
                self.segs.insert(j, piece)
                self.off = 0
            else:
                self.segs.insert(j + 1, piece)
                self.off = len(word) - 1
            if seg[2] == 0:
                self.segs.remove(seg)
            self.si = next(i for i, x in enumerate(self.segs) if x is piece)
            break
        self.merge_e()

    def merge_e(self):
        hs = self.segs[self.si]
        merged = []
        for s in self.segs:
            if s[0] == "W" and s[2] == 0:
                continue
            if merged and merged[-1][0] == "E" and s[0] == "E":
                if s is hs:
                    self.off += len(merged[-1][1])
                    merged[-1][1].extend(s[1])
                    hs = merged[-1]
                else:
                    merged[-1][1].extend(s[1])
                continue
            if merged and merged[-1][0] == "W" and s[0] == "W" and merged[-1][1] == s[1]:
                merged[-1][2] += s[2]
                continue
            merged.append(s)
        self.segs = merged
        self.si = next(i for i, x in enumerate(self.segs) if x is hs)

    def step(self):
        cells = self.segs[self.si][1]
        b = cells[self.off]
        tr = self.T[(self.state, b)]
        if tr is None:
            return False
        v, d, ns = tr
        cells[self.off] = v
        self.state = ns
        self.steps += 1
        self.off += d
        if self.off < 0 or self.off >= len(cells):
            self.move_out(d)
        return True

    def normalize(self):
        out = []
        head_seg = self.segs[self.si]
        for seg in self.segs:
            if seg[0] == "W" and seg[2] == 0:
                continue
            if out and out[-1][0] == "W" and seg[0] == "W" and out[-1][1] == seg[1]:
                out[-1][2] += seg[2]
                continue
            out.append(seg)
        self.segs = out
        self.si = next(i for i, s in enumerate(self.segs) if s is head_seg)

    def compress(self, maxp=12, kmin=8):
        hs0 = self.segs[self.si]
        new = []
        for idx, seg in enumerate(self.segs):
            if seg[0] != "E" or len(seg[1]) < maxp * kmin:
                new.append(seg)
                continue
            cells = seg[1]
            ishead = idx == self.si
            pieces = []
            i = 0
            start = 0
            n = len(cells)
            while i < n:
                found = None
                for p in range(1, maxp + 1):
                    if i + p * kmin > n:
                        break
                    j = i + p
                    while j + p <= n and cells[j:j + p] == cells[i:i + p]:
                        j += p
                    c = (j - i) // p
                    if c >= kmin and (found is None or c * p > found[1] * found[0]):
                        found = (p, c)
                if found and not (ishead and i <= self.off < i + found[0] * found[1]):
                    p, c = found
                    if i > start:
                        pieces.append(["E", cells[start:i]])
                    pieces.append(["W", cells[i:i + p], c])
                    i += p * c
                    start = i
                else:
                    i += 1
            if start < n:
                pieces.append(["E", cells[start:n]])
            if ishead:
                pos = 0
                for q in pieces:
                    ln = len(q[1]) if q[0] == "E" else len(q[1]) * q[2]
                    if q[0] == "E" and pos <= self.off < pos + ln:
                        q.append("HEAD")
                        self.off -= pos
                        break
                    pos += ln
            new.extend(pieces)
        self.segs = new
        found = False
        for i, s in enumerate(self.segs):
            if s[0] == "E" and len(s) == 3 and s[2] == "HEAD":
                s.pop()
                self.si = i
                found = True
        if not found:
            self.si = next(i for i, x in enumerate(self.segs) if x is hs0)
        self.normalize()
        merged = []
        hs = self.segs[self.si]
        for s in self.segs:
            if merged and merged[-1][0] == "E" and s[0] == "E":
                if s is hs:
                    self.off += len(merged[-1][1])
                    merged[-1][1].extend(s[1])
                    hs = merged[-1]
                else:
                    merged[-1][1].extend(s[1])
                continue
            merged.append(s)
        self.segs = merged
        self.si = next(i for i, s in enumerate(self.segs) if s is hs)

    def expand(self):
        cells = []
        head = None
        for i, s in enumerate(self.segs):
            if i == self.si:
                head = len(cells) + self.off
            if s[0] == "E":
                cells.extend(s[1])
            else:
                cells.extend(s[1] * s[2])
        while cells and cells[0] == 0 and head > 0:
            cells.pop(0)
            head -= 1
        while cells and cells[-1] == 0 and head < len(cells) - 1:
            cells.pop()
        return cells, head

    def summary(self):
        out = []
        for i, s in enumerate(self.segs):
            if s[0] == "E":
                t = "".join(map(str, s[1]))
                out.append(("*" if i == self.si else "") + (t if len(t) < 40 else t[:18] + ".." + t[-18:]))
            else:
                out.append("(" + "".join(map(str, s[1])) + ")^" + str(s[2]))
        return " ".join(out)


def load(path):
    with open(path) as f:
        h = f.readline().split()
        cells = [int(c) for c in f.readline().strip()]
    return int(h[0]), int(h[1]), cells


if __name__ == "__main__":
    tm, path, maxsteps, rep = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    T = parse(tm)
    head, st, cells = load(path)
    S = SegTape(T, cells, head, st)
    S.compress()
    it = 0
    while S.steps < maxsteps:
        if not S.step():
            print("HALT after", S.steps, "steps from snapshot", S.summary()[:300], flush=True)
            sys.exit(0)
        it += 1
        if it % 100000 == 0:
            S.compress()
        if it % rep == 0:
            print(S.steps, S.summary()[:400], flush=True)
    print("no halt within", maxsteps)
