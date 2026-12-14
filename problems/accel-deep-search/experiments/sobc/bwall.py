import sys, subprocess
tm=sys.argv[1]; N=sys.argv[2]; frm=sys.argv[3]; cnt=sys.argv[4]; per=int(sys.argv[5]) if len(sys.argv)>5 else 0
out=subprocess.run([sys.argv[0].replace("bwall.py","bounces"),tm,N,"100000","R",frm,cnt],capture_output=True,text=True).stdout
prev=None
for line in out.splitlines():
    parts=line.split()
    if len(parts)<3: print(line); continue
    b,st,t=parts
    best=None
    for p in ([per] if per else range(2,13)):
        w=t[-p:]; k=0; e=len(t)
        while e-p>=0 and t[e-p:e]==w: e-=p; k+=1
        if best is None or k*p>best[0]*len(best[1]): best=(k,w,e)
    k,w,e=best
    core=t[:e]
    s=f"{b:>7} {st} {core[-70:]:>70} ({w})^{k}"
    if s.split()[2]!=prev: print(s)
    prev=s.split()[2]
