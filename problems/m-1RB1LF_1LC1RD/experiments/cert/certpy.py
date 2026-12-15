import itertools
NV=6
def L(c,cs=()):
    cs=tuple(cs)
    while cs and cs[-1]==0: cs=cs[:-1]
    return (c,cs)
def lin_add(a,b):
    n=max(len(a[1]),len(b[1])); x=list(a[1])+[0]*(n-len(a[1])); y=list(b[1])+[0]*(n-len(b[1]))
    return L(a[0]+b[0],[p+q for p,q in zip(x,y)])
def lin_scale(k,a): return L(k*a[0],[k*x for x in a[1]])
def lin_dec(a): return L(a[0]-1,a[1])
def lin_isconst(a,k): return a[0]==k and all(x==0 for x in a[1])
def lin_beq(a,b): return L(*a)==L(*b)
def lin_div(k,a):
    if a[0]%k or any(x%k for x in a[1]): return None
    return L(a[0]//k,[x//k for x in a[1]])
def lin_var(i): return L(0,[0]*i+[1])
def lin_eval(a,v): return a[0]+sum(c*v[i] for i,c in enumerate(a[1]))
def lin_subst_all(a,sig):
    r=L(a[0])
    for i,c in enumerate(a[1]):
        if c: r=lin_add(r,lin_scale(c, sig[i] if i<len(sig) else lin_var(i)))
    return r
def lin_str(a):
    t=[str(a[0])] if a[0] or not any(a[1]) else []
    for i,c in enumerate(a[1]):
        if c: t.append(('%d*'%c if c!=1 else '')+'v%d'%i)
    return '+'.join(t)
def lin_lean(a): return '⟨%d, [%s]⟩'%(a[0],', '.join(map(str,a[1])))
def seg(b,e): return (tuple(b),L(*e) if isinstance(e,tuple) else L(e))
def seg_lean(s): return '⟨[%s], %s⟩'%(', '.join(map(str,s[0])),lin_lean(s[1]))
def side_lean(A): return '['+', '.join(seg_lean(s) for s in A)+']'
def sc_lean(c): return '⟨%d, %s, %s, %s⟩'%(c[0],'true' if c[1] else 'false',side_lean(c[2]),side_lean(c[3]))
def parse_tm(s):
    rows=s.split('_'); T={}
    for i,r in enumerate(rows):
        for b in range(2):
            t=r[3*b:3*b+3]
            if t[2]=='-': T[(i,b)]=None
            else: T[(i,b)]=(int(t[0]),t[1]=='R',ord(t[2])-65)
    return T
class Engine:
    def __init__(s,tm,dflt=True):
        s.T=parse_tm(tm); s.dflt=dflt
    def pophead(s,A):
        if not A: return (0,()) if s.dflt else None
        b,e=A[0]
        if len(b)==1 and lin_isconst(e,1): return (b[0],A[1:])
        return None
    def symstep(s,c):
        q,dr,Ls,Rs=c
        side=Rs if dr else Ls
        p=s.pophead(side)
        if p is None: return None
        x,rest=p; tr=s.T[(q,x)]
        if tr is None: return None
        w,right,q2=tr
        if dr:
            if right: return (q2,True,((( w,),L(1)),)+Ls,rest)
            else: return (q2,False,Ls,(((w,),L(1)),)+rest)
        else:
            if right: return (q2,True,(((w,),L(1)),)+rest,Rs)
            else: return (q2,False,rest,(((w,),L(1)),)+Rs)
    def runR(s,f,q,lw,rw):
        lw=list(lw); rw=list(rw)
        while True:
            if not rw: return (q,tuple(lw))
            if f==0: return None
            f-=1; x=rw.pop(0); tr=s.T[(q,x)]
            if tr is None: return None
            w,right,q2=tr
            if right: lw.insert(0,w); q=q2
            else:
                if not lw: return None
                y=lw.pop(0); rw=[y,w]+rw; q=q2
    def runL(s,f,q,rw,lw):
        rw=list(rw); lw=list(lw)
        while True:
            if not lw: return (q,tuple(rw))
            if f==0: return None
            f-=1; x=lw.pop(0); tr=s.T[(q,x)]
            if tr is None: return None
            w,right,q2=tr
            if not right: rw.insert(0,w); q=q2
            else:
                if not rw: return None
                y=rw.pop(0); lw=[y,w]+lw; q=q2
    def shift(s,c):
        q,dr,Ls,Rs=c
        if dr:
            if not Rs: return None
            b,e=Rs[0]; r=s.runR(512,q,(),b)
            if r and r[0]==q: return (q,True,((r[1],e),)+Ls,Rs[1:])
            return None
        else:
            if not Ls: return None
            b,e=Ls[0]; r=s.runL(512,q,(),b)
            if r and r[0]==q: return (q,False,Ls[1:],((r[1],e),)+Rs)
            return None
def rwlocal(op,A,arg=None,arg2=None):
    A=list(A)
    if op=='splitF':
        if A and A[0][1][0]>=1: return tuple([(A[0][0],L(1)),(A[0][0],lin_dec(A[0][1]))]+A[1:])
    elif op=='splitB':
        if A and A[0][1][0]>=1: return tuple([(A[0][0],lin_dec(A[0][1])),(A[0][0],L(1))]+A[1:])
    elif op=='merge':
        if len(A)>=2 and A[0][0]==A[1][0]: return tuple([(A[0][0],lin_add(A[0][1],A[1][1]))]+A[2:])
    elif op=='unpack':
        if A and lin_isconst(A[0][1],1): return tuple([((x,),L(1)) for x in A[0][0]]+A[1:])
    elif op=='pack':
        k=arg; xs=[]
        for i in range(k):
            if i>=len(A) or len(A[i][0])!=1 or not lin_isconst(A[i][1],1): return None
            xs.append(A[i][0][0])
        return tuple([(tuple(xs),L(1))]+A[k:])
    elif op=='zdrop':
        if A and lin_isconst(A[0][1],0): return tuple(A[1:])
    elif op=='group':
        k=arg
        if A:
            e2=lin_div(k,A[0][1])
            if e2 is not None: return tuple([(A[0][0]*k,e2)]+A[1:])
    elif op=='ungroup':
        k,b0=arg,tuple(arg2)
        if A and A[0][0]==b0*k: return tuple([(b0,lin_scale(k,A[0][1]))]+A[1:])
    elif op=='rot':
        j=arg
        if len(A)>=2 and A[1][0]==A[0][0][:j] and lin_isconst(A[1][1],1):
            return tuple([A[1],(A[0][0][j:]+A[0][0][:j],A[0][1])]+A[2:])
    elif op=='rotB':
        j=arg
        if len(A)>=2 and lin_isconst(A[0][1],1) and len(A[0][0])==j and A[1][0][len(A[1][0])-j:]==A[0][0]:
            return tuple([(A[0][0]+A[1][0][:len(A[1][0])-j],A[1][1]),A[0]]+A[2:])
    elif op=='zins':
        return tuple([(tuple(arg),L(0))]+A)
    return None
def rwat(op,p,A,arg=None,arg2=None):
    if p==0: return rwlocal(op,A,arg,arg2)
    if not A: return None
    r=rwat(op,p-1,A[1:],arg,arg2)
    return None if r is None else (A[0],)+r
def rw_lean(op,arg=None,arg2=None):
    if op in ('pack','group','rot','rotB'): return '(.%s %d)'%(op,arg)
    if op=='ungroup': return '(.ungroup %d [%s])'%(arg,', '.join(map(str,arg2)))
    if op=='zins': return '(.zins [%s])'%', '.join(map(str,arg))
    return '.'+op
def droptail(A):
    if A and all(x==0 for x in A[-1][0]): return tuple(A[:-1])
    return None
def sc_subst(c,sig):
    q,dr,Ls,Rs=c
    f=lambda A: tuple((b,lin_subst_all(e,sig)) for b,e in A)
    return (q,dr,f(Ls),f(Rs))
def sc_beq(a,b):
    return a[0]==b[0] and a[1]==b[1] and len(a[2])==len(b[2]) and len(a[3])==len(b[3]) and all(x[0]==y[0] and lin_beq(x[1],y[1]) for x,y in zip(a[2]+a[3],b[2]+b[3]))
def sc_str(c):
    q,dr,Ls,Rs=c
    fs=lambda s: ''.join(map(str,s[0]))+('' if lin_isconst(s[1],1) else '^(%s)'%lin_str(s[1]))
    left=' '.join(fs((s[0][::-1],s[1])) for s in Ls[::-1])
    right=' '.join(fs(s) for s in Rs)
    st='ABCDEF'[q]
    return ('%s <%s %s'%(left,st,right)) if not dr else ('%s %s> %s'%(left,st,right))
def iterL(k,ds):
    return [lin_var(i) if i==k else lin_add(lin_var(i),L(ds[i])) for i in range(len(ds))]
def iterR(k,ds):
    return [L(0) if i==k else lin_add(lin_var(i),lin_scale(ds[i],lin_var(k))) for i in range(len(ds))]
def match_pre(sig,P,A):
    if len(P)>len(A): return None
    for p,a in zip(P,A):
        if p[0]!=a[0] or not lin_beq(lin_subst_all(p[1],sig),a[1]): return None
    return tuple(A[len(P):])
def apply_rule(r,sig,c):
    lhs,rhs,plus,dflt=r
    if lhs[0]!=c[0] or lhs[1]!=c[1]: return None
    rl=match_pre(sig,lhs[2],c[2]); rr=match_pre(sig,lhs[3],c[3])
    if rl is None or rr is None: return None
    sub=lambda A: tuple((b,lin_subst_all(e,sig)) for b,e in A)
    return (rhs[0],rhs[1],sub(rhs[2])+rl,sub(rhs[3])+rr)
def sc_subst1(c,i,f):
    sig=[lin_var(j) for j in range(i)]+[f]
    return sc_subst(c,sig)
