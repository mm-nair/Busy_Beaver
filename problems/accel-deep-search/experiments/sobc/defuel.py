import sys
src, keep, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
with open(src) as f:
    head, st, steps = f.readline().split()
    cells = f.readline().strip()
head = int(head)
word = "111110"
best = (0, -1)
i = cells.find(word)
while i != -1:
    j = i
    while cells.startswith(word, j):
        j += 6
    c = (j - i) // 6
    if c > best[0]:
        best = (c, i)
    i = cells.find(word, j)
c, s = best
dele = (c - keep) * 6
if head < s:
    raise SystemExit("head left of fuel")
cells2 = cells[:s] + cells[s + dele:]
head2 = head - dele
with open(out, "w") as f:
    f.write(f"{head2} {st} 0\n{cells2}\n")
L = cells[:s].strip("0")
print("fuel", c, "kept", keep, "prefix runs", [len(x) for x in L.split("0")])
