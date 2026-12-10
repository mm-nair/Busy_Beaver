import sys
sys.path.insert(0, sys.argv[1])
exec(open(sys.argv[1] + "/runs.py").read().split("f,ph,frm,mod")[0])
for fn in sys.argv[2:]:
    with open(fn) as f:
        h = f.readline().split()
        t = f.readline().strip()
    s = t.strip("0")
    i = s.find("111110" * 50)
    j = i
    while s.startswith("111110", j):
        j += 6
    pre = s[:i]
    post = s[j:j + 4000]
    rp = [len(x) for x in pre.split("0")]
    rq = [len(x) for x in post.split("0")]
    print(fn.split("/")[-1], "steps", h[2], "| prefix:", compress(rp)[:90], "| after fuel:", compress(rq)[:260])
