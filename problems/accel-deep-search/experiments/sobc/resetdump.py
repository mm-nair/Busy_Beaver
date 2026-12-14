import sys
from wallsim import parse, from_file, recompress, expand_cells
tm, path, word, out, thresh = sys.argv[1], sys.argv[2], [int(c) for c in sys.argv[3]], sys.argv[4], int(sys.argv[5])
T = parse(tm)
W = from_file(T, path, word)
it = 0
while True:
    if not W.step():
        print("HALT after", W.steps, flush=True)
        sys.exit(0)
    it += 1
    if it % 4096 == 0:
        W.absorb()
    if it % 200000 == 0 and W.k == 0:
        W = recompress(W)
    if W.k > 1000 and len(W.right) > thresh:
        cells, head = expand_cells(W)
        with open(out, "w") as f:
            f.write(f"{head} {W.state} {W.steps}\n")
            f.write("".join(map(str, cells)) + "\n")
        print("dumped at steps", W.steps, "k", W.k, "cells", len(cells), flush=True)
        sys.exit(0)
