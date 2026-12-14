import sys
def compress(r):
    out=[];i=0
    while i<len(r):
        best=(1,1)
        for p in range(1,5):
            k=1
            while r[i+k*p:i+(k+1)*p]==r[i:i+p] and i+(k+1)*p<=len(r): k+=1
            if k>=3 and k*p>best[0]*best[1]: best=(p,k)
        p,k=best
        if k>=3: out.append("["+",".join(map(str,r[i:i+p]))+"]^"+str(k)); i+=p*k
        else: out.append(str(r[i])); i+=1
    return " ".join(out)
f,ph,frm,mod=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
for line in open(f):
    p=line.split()
    if len(p)<3 or p[1]!=ph: continue
    b=int(p[0])
    if b<frm or b%mod!=1: continue
    t=p[2].rstrip("0")
    runs=[len(x) for x in t.split("0")]
    print(b, compress(runs)[:200])
