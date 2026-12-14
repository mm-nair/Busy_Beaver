import sys
from wallsim import parse, from_file, recompress
tm, path, word, out = sys.argv[1], sys.argv[2], [int(c) for c in sys.argv[3]], sys.argv[4]
T = parse(tm)
W = from_file(T, path, word)
it = 0
prevk = 0
while True:
    if not W.step():
        print("HALT after", W.steps, flush=True)
        sys.exit(0)
    it += 1
    if it % 4096 == 0:
        W.absorb()
    if it % 200000 == 0 and W.k == 0:
        W = recompress(W)
    if prevk > 1000 and W.k < prevk:
        with open(out, "w") as f:
            f.write(f"{W.state} {W.region} {W.idx} {W.k} {W.steps}\n")
            f.write("".join(map(str, W.left)) + "\n")
            f.write("".join(map(str, W.word)) + "\n")
            f.write("".join(map(str, W.right)) + "\n")
        print("conversion starts at steps", W.steps, "k", W.k, "region", W.region, flush=True)
        sys.exit(0)
    prevk = W.k
