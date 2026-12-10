import sys
from wallsim import parse, from_file, recompress
from fuellaw import fuel
tm, path, word, out = sys.argv[1], sys.argv[2], [int(c) for c in sys.argv[3]], sys.argv[4]
T = parse(tm)
W = from_file(T, path, word)
it = 0
while True:
    if not W.step():
        print("HALT after", W.steps, "steps", flush=True)
        sys.exit(0)
    it += 1
    if it % 4096 == 0:
        W.absorb()
    if it % 200000 == 0:
        if W.k == 0:
            W = recompress(W)
        if W.k > 1000 and fuel(W.left) >= 20:
            with open(out, "w") as f:
                f.write(f"{W.state} {W.region} {W.idx} {W.k} {W.steps}\n")
                f.write("".join(map(str, W.left)) + "\n")
                f.write("".join(map(str, W.word)) + "\n")
                f.write("".join(map(str, W.right)) + "\n")
            print("conversion underway at steps", W.steps, "k", W.k, "fuel so far", fuel(W.left), flush=True)
            sys.exit(0)
    if it % 50000000 == 0:
        print("progress steps", W.steps, "k", W.k, "|L|", len(W.left), "|R|", len(W.right), flush=True)
