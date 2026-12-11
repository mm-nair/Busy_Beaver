import sys; sys.path.insert(0,'.')
import gen431b as g
g.LEFT[0]='l'; g.RIGHT[0]='r'
SEP="1010100"
SN="ABCDEF"
def run_step(state,leftdisp,sep,n):
    segs=[("lit",leftdisp+sep+("10"*n if isinstance(n,int) else ""))]
    if not isinstance(n,int): segs.append(("blk","10",n))
    segs.append(("lit",SEP))
    t=g.Tape(segs,0,len(leftdisp),SN.index(state))
    def w(t): return t.si==len(t.segs)-1 and t.off==0 and len(t.segs[t.si][1])>=1
    cnt=[0]
    def w2(t):
        if t.si==len(t.segs)-1 and t.off==0: return True
        return False
    g.WATCH[0]=w2
    try:
        ev,used=g.run(t,lambda t,k:False,max_steps=50000,allow_peel=True)
    except Exception as e: return ("FAIL",str(e)[:80])
    snap=ev[-1][1]
    segs2,si,off,st=snap
    nxt=segs2[si][1][:7]
    lastlit=None
    for s in reversed(segs2[:si]):
        if s[0]=="lit" and s[1]: lastlit=s[1]; break
    return ("OK",st,nxt,ev)
carries=[("C","1111",SEP)]
seen=set(carries); dq=list(carries); table={}
while dq:
    c=dq.pop(0)
    st,ld,sep=c
    for n in (3,4,"(n + 5)"):
        r=run_step(st,ld,sep,n)
        if r[0]!="OK":
            r2=run_step(st,"1010101010101011111"[-12:]+ld,sep,n)
            if r2[0]!="OK": table[(c,n)]=r; print(c,n,"FAIL",r[1]); continue
            r=r2
        _,st2,nxt,ev=r
        segs2,si,off,_=ev[-1][1]
        lit=""
        for s in reversed(segs2[:si]):
            if s[0]=="lit": lit=s[1]+lit
            else: break
            if len(lit)>=8: break
        c2=(st2,lit[-4:] if len(lit)>=4 else lit,nxt)
        table[(c,n)]=c2
        print(c,n,"->",c2)
        if c2 not in seen: seen.add(c2); dq.append(c2)
print(len(seen),"carry types")
