import sys
from tm import parse
def encStack(s):
    out=[]
    for a in s: out+= [1]*(a+1)+[0]
    return out
def strip(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return tuple(l)
def hr(q,l,r):
    r=list(r)+[0]
    return (q,r[0],strip(l),strip(r[1:]))
def hl(q,l,r):
    l=list(l)+[0]
    return (q,l[0],strip(l[1:]),strip(r))
A,B,C,D,E,F=range(6)
def bumpHead(s): return [0] if not s else [s[0]+1]+s[1:]
def bumpHeadBy(k,s):
    for _ in range(k): s=bumpHead(s)
    return s
def s3_next(s):
    t,a,b,L,r,R=s
    if t=="C":
        if a==0:
            if b==0: return None
            bb=b-1
            if bb%2==0: return ("F",bb+3,0,[],r,R) if not L else ("F",bb+3,L[0]+1,L[1:],r,R)
            return ("C",2*(bb//2),0,[],0,[r+1]+R) if not L else ("C",2*(bb//2),L[0]+1,L[1:],0,[r+1]+R)
        return ("F",a-1,b,L,0,[r]+R)
    ap=a+2*(r//2)
    if r%2==0:
        if R==[]: return ("C",ap+2,b,L,0,[])
        if R==[0]: return ("F",0,b+1,L,ap,[])
        if R[0]==0:
            e=R[1]; Rp=R[2:]
            return ("F",ap+3,b+1,L,e,Rp) if ap%2==0 else ("C",2*(ap//2),b+1,L,0,[e+1]+Rp)
        return ("F",0,b+1,L,ap,[R[0]-1]+R[1:])
    if R==[]: return ("C",ap,b,L,0,[0])
    return ("F",0,ap+1,[b]+L,R[0],R[1:])
def s3_enc(s):
    t,a,b,L,r,R=s
    left=encStack(([a+1] if t=="C" else [a])+[b]+L)
    return hr(C if t=="C" else F,left,[0]+[1]*r+[0]+encStack(R))
def sweepD(a,b,L,R):
    for d in R: a,b,L=d,a,[b]+L
    return ("D",a,b,L,[])
def s2_next(s):
    if s[0]=="D":
        _,a,b,L,R=s; k=a//2
        if a%2==0: return ("E",b+k,L,[k]) if not R else ("E",b+k,L,[R[0]+k+1]+R[1:])
        return ("D",k,b+k+2,bumpHead(L),[]) if not R else sweepD(R[0]+k+1,b+k+2,bumpHead(L),R[1:])
    _,a,L,R=s
    if a==0: return None if not L else ("E",L[0],L[1:],[0]+R)
    if a==1: return sweepD(0,1,[0],R) if not L else sweepD(0,L[0]+2,bumpHead(L[1:]),R)
    return ("D",a-2,0,[],[0]+R) if not L else ("D",a-2,L[0]+1,L[1:],[0]+R)
def s2_enc(s):
    if s[0]=="D":
        _,a,b,L,R=s; return hr(D,encStack([a,b]+L),[0]+encStack(R))
    _,a,L,R=s; return hl(E,[1,0]+encStack([a]+L),encStack(R))
def bump1(s): return (0,[]) if not s else (s[0]+1,s[1:])
def bump2(s): return (1,[]) if not s else (s[0]+2,s[1:])
def stepZero(b,d,L,R):
    c,Lp=bump2(L)
    if b==0: r,Rp=bump1(R); return ("CR",d+1,c,Lp,r,Rp)
    if b==1: return ("CR",0,c,Lp,d+1,R)
    return ("CR",b-2,c,Lp,0,[d]+R)
def stepOne(b,L,R):
    if not R: return ("CR",0,b+5,L,0,[])
    if R[0]==0:
        if len(R)==1: return ("CR",0,b+5,L,0,[])
        r,Rp=bump1(R[2:]); return ("CR",R[1]+1,b+5,L,r,Rp)
    r,Rp=bump1(R[1:]); return ("CR",R[0]-1,b+5,L,r,Rp)
def s5_next(s):
    _,a,b,L,d,R=s
    if d==0:
        q=a//3; b1=b+2*q; R1=bumpHeadBy(q,R)
        if a%3==0: return stepZero(b1,0,L,R1)
        if a%3==1: return stepOne(b1,L,R1)
        r,Rp=bump1(R1); return ("CR",0,b1+2,L,r+1,Rp)
    if a==0: return stepZero(b,d,L,R)
    if a==1: return None
    r,Rp=bump1(R); return ("CR",d,a-1,[b]+L,r,Rp)
def s5_enc(s):
    _,a,b,L,d,R=s; return hr(C,encStack([a,b]+L),[0]+[1]*d+[0]+encStack(R))
M={"s3":("1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA",s3_next,s3_enc,("F",1,0,[],0,[])),
   "s2":("1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA",s2_next,s2_enc,("D",1,0,[],[])),
   "s5":("1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA",s5_next,s5_enc,("CR",0,0,[],0,[]))}
def raw_iter(tm):
    T=parse(tm); tape={}; pos=0; st=0
    while True:
        lo=min(list(tape)+[pos]); hi=max(list(tape)+[pos])
        left=[tape.get(p,0) for p in range(pos-1,lo-1,-1)]
        right=[tape.get(p,0) for p in range(pos+1,hi+1)]
        yield (st,tape.get(pos,0),strip(left),strip(right))
        tr=T[(st,tape.get(pos,0))]
        if tr is None: return
        w,dd,ns=tr; tape[pos]=w; pos+=dd; st=ns
if __name__=='__main__':
    name=sys.argv[1]; K=int(sys.argv[2])
    tm,nx,enc,s=M[name]
    it=raw_iter(tm); steps=0; ok=0
    target=enc(s)
    for cfg in it:
        steps+=1
        if cfg==target:
            ok+=1
            if ok>=K: break
            s=nx(s)
            if s is None: print("macro halt"); break
            target=enc(s)
        if steps>5_000_000: print("FAIL: target not reached",ok,s); sys.exit(1)
    print(name,"OK",ok,"macro states matched in",steps,"raw steps; last",str(s)[:120])
