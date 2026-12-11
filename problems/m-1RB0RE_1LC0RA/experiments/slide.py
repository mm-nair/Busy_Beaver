import sys,random
sys.path.insert(0,'.')
from hubstep import next_hub
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); y=int(sys.argv[3])
pairs=[]
for t in range(N):
    n=random.randint(1,6); sizes=[random.randint(1,12) for _ in range(n)]
    J="1".join("01"*a for a in sizes)+"00"
    x=random.randint(9,40)
    r=next_hub(x,y,J)
    if r[0]!="A": continue
    before=("10"*x+"1"*y+J).rstrip("0")
    after=r[2].rstrip("0")
    if len(after)!=len(before)+6: continue
    pairs.append((before,after))
print("pairs",len(pairs))
MODE="R"
for w in range(0,16):
    table={}; ok=True
    for b,a in pairs:
        L=len(b); bb="2"*(w+8)+b+"2"*(w+8)
        for i in range(L):
            j=len(a)-L+i
            key=bb[i+8:i+8+2*w+1]
            v=a[j]
            if table.setdefault(key,v)!=v: ok=False; break
        if not ok: break
    print("radius",w,"consistent" if ok else "inconsistent", len(table))
    if ok: break
