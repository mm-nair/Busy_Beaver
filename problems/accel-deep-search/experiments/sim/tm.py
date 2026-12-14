import sys
def parse(s):
    T={}
    for i,grp in enumerate(s.split("_")):
        for b in range(2):
            t=grp[3*b:3*b+3]
            if t[2] in "-HZ": T[(i,b)]=None
            else: T[(i,b)]=(int(t[0]),1 if t[1]=="R" else -1,ord(t[2])-65)
    return T
def run(s,steps,show=0,width=100,every=1):
    T=parse(s); tape={}; pos=0; st=0
    lo=hi=0
    for n in range(steps):
        if show and n%every==0:
            row="".join(("#" if tape.get(p,0) else ".") if p!=pos else "ABCDEF"[st] for p in range(-width//2,width//2))
            print(f"{n:8d} {row}")
        tr=T[(st,tape.get(pos,0))]
        if tr is None: return ("halt",n,pos,st)
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns; lo=min(lo,pos); hi=max(hi,pos)
    return ("run",steps,lo,hi)
if __name__=="__main__":
    s=sys.argv[1]; steps=int(sys.argv[2]); show=int(sys.argv[3]) if len(sys.argv)>3 else 0
    width=int(sys.argv[4]) if len(sys.argv)>4 else 100; every=int(sys.argv[5]) if len(sys.argv)>5 else 1
    print(run(s,steps,show,width,every))
