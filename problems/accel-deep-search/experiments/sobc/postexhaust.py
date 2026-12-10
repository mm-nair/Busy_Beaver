import sys
from wallsim import parse, from_file, recompress
tm, path, word, maxsteps, rep = sys.argv[1], sys.argv[2], [int(c) for c in sys.argv[3]], int(sys.argv[4]), int(sys.argv[5])
T = parse(tm)
W = from_file(T, path, word)
it = 0
while W.steps < maxsteps:
    if not W.step():
        print("HALT after", W.steps, "steps from snapshot; k", W.k, "|left|", len(W.left), "|right|", len(W.right), flush=True)
        sys.exit(0)
    it += 1
    if it % 4096 == 0:
        W.absorb()
    if it % 200000 == 0 and (W.k == 0 or len(W.left) + len(W.right) > 400):
        W = recompress(W)
    if it % rep == 0:
        L = "".join(map(str, W.left)).strip("0")
        print(W.steps, "k", W.k, "word", "".join(map(str, W.word)), "|L|", len(W.left), "|R|", len(W.right), "left", L[:100], flush=True)
print("no halt within", maxsteps)
