import sys
src, dk, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
with open(src) as f:
    st, region, idx, k, steps = f.readline().split()
    left = f.readline().strip()
    word = f.readline().strip()
    right = f.readline().strip()
k = int(k) + dk
idx = int(idx)
cells = left + word * k + right
head = idx if region == "L" else len(left) + len(word) * k + idx
with open(out, "w") as f:
    f.write(f"{head} {st} {steps}\n{cells}\n")
