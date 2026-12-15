from certpy import *
class Fail(Exception): pass
class Driver:
    def __init__(s,eng,c):
        s.e=eng; s.c=c; s.ins=[]; s.nsteps=0
    def emit_rw(s,left,p,op,arg=None,arg2=None):
        q,dr,Ls,Rs=s.c
        A=Ls if left else Rs
        r=rwat(op,p,A,arg,arg2)
        if r is None: raise Fail('rw failed %s %s %s on %s'%(op,p,arg,sc_str(s.c)))
        s.c=(q,dr,r,Rs) if left else (q,dr,Ls,r)
        s.ins.append('.rw %s %d %s'%('true' if left else 'false',p,rw_lean(op,arg,arg2)))
    def step(s):
        c2=s.e.symstep(s.c)
        if c2 is None: raise Fail('step failed at '+sc_str(s.c))
        s.c=c2; s.ins.append('.step'); s.nsteps+=1
    def shift(s):
        c2=s.e.shift(s.c)
        if c2 is None: return False
        s.c=c2; s.ins.append('.shift'); return True
    def headside(s):
        q,dr,Ls,Rs=s.c
        return (Rs,False) if dr else (Ls,True)
    def tick(s):
        q,dr,Ls,Rs=s.c
        A,left=s.headside()
        if not A: s.step(); return
        b,e=A[0]
        if lin_isconst(e,0): s.emit_rw(left,0,'zdrop'); return
        if len(b)==1 and lin_isconst(e,1): s.step(); return
        if lin_isconst(e,1): s.emit_rw(left,0,'unpack'); return
        if not any(e[1]) and e[0]>=2:
            s.emit_rw(left,0,'splitF'); s.emit_rw(left,0,'unpack'); return
        if s.shift(): return
        if len(b)==1:
            x=b[0]
            for k in range(2,7):
                for r in range(0,k):
                    if e[0]-r<0 or e[0]-r<0: continue
                    if (e[0]-r)%k or any(cc%k for cc in e[1]): continue
                    st=q; ok=True
                    tr_ok=True
                    st2=q
                    for _ in range(r):
                        t=s.e.T[(st2,x)]
                        if t is None or t[1]!=(not left): tr_ok=False; break
                        st2=t[2]
                    if not tr_ok: continue
                    if left: res=s.e.runL(512,st2,(),(x,)*k)
                    else: res=s.e.runR(512,st2,(),(x,)*k)
                    if res and res[0]==st2 and (e[0]-r)//k>=0:
                        for _ in range(r):
                            s.emit_rw(left,0,'splitF'); s.step()
                        s.emit_rw(left,0,'group',k)
                        if not s.shift(): raise Fail('group shift failed')
                        return
        if e[0]>=1:
            s.emit_rw(left,0,'splitF'); s.emit_rw(left,0,'unpack'); return
        raise Fail('need case split at '+sc_str(s.c))
    def run(s,stop,maxit=100000):
        for it in range(maxit):
            if stop(s.c): return True
            s.tick()
        raise Fail('maxit')
class RuleBook:
    def __init__(s,eng):
        s.eng=eng; s.rules=[]; s.rdefs=[]
    def prove(s,lhs,rhs,plus,dflt,script_fn):
        d=Driver(s.eng,lhs); d.rb=s; d.dflt=dflt
        script_fn(d)
        if not sc_beq(d.c,rhs): raise Fail('rule proof mismatch:\n got %s\n want %s'%(sc_str(d.c),sc_str(rhs)))
        if plus and d.nsteps==0 and not d.used_plus: raise Fail('plus rule without steps')
        d.ins.append('.done')
        s.rules.append((lhs,rhs,plus,dflt)); s.rdefs.append(('prove',(lhs,rhs,plus,dflt),list(d.ins)))
        return len(s.rules)-1
    def iterate(s,j,S,k,ds):
        lhs,rhs,plus,dflt=s.rules[j]
        if not sc_beq(lhs,sc_subst(S,[lin_var(i) for i in range(k)]+[lin_add(lin_var(k),L(1))])): raise Fail('iter lhs mismatch')
        if not sc_beq(rhs,sc_subst(S,iterL(k,ds))): raise Fail('iter rhs mismatch\n %s\n %s'%(sc_str(rhs),sc_str(sc_subst(S,iterL(k,ds)))))
        r=(S,sc_subst(S,iterR(k,ds)),False,dflt)
        s.rules.append(r); s.rdefs.append(('iter',j,S,k,ds))
        return len(s.rules)-1
def _app(s,j,sig):
    r=s.rb.rules[j]
    c2=apply_rule(r,sig,s.c)
    if c2 is None: raise Fail('app %d failed on %s'%(j,sc_str(s.c)))
    s.c=c2; s.ins.append('.app %d [%s]'%(j,', '.join(lin_lean(x) for x in sig)))
    if r[2]: s.used_plus=True
Driver.app=_app
Driver.used_plus=False
def _rwL(s,p,op,arg=None,arg2=None): s.emit_rw(True,p,op,arg,arg2)
def _rwR(s,p,op,arg=None,arg2=None): s.emit_rw(False,p,op,arg,arg2)
Driver.rwL=_rwL; Driver.rwR=_rwR
def _steps(s,n):
    for _ in range(n): s.tick()
Driver.ticks=_steps
def _cstep(s,n=1):
    for _ in range(n):
        q,dr,Ls,Rs=s.c
        A,left=s.headside()
        while A and not (len(A[0][0])==1 and lin_isconst(A[0][1],1)):
            b,e=A[0]
            if lin_isconst(e,0): s.emit_rw(left,0,'zdrop')
            elif lin_isconst(e,1): s.emit_rw(left,0,'unpack')
            elif e[0]>=1: s.emit_rw(left,0,'splitF'); s.emit_rw(left,0,'unpack')
            else: raise Fail('cstep needs split at '+sc_str(s.c))
            A,left=s.headside()
        s.step()
Driver.cstep=_cstep
def unify_side(P,A,sig):
    if len(P)>len(A): return False
    for p,a in zip(P,A):
        if p[0]!=a[0]: return False
        pc,pcs=p[1]
        nz=[(i,x) for i,x in enumerate(pcs) if x]
        if not nz:
            if not lin_beq(p[1],a[1]): return False
            continue
        if len(nz)!=1 or nz[0][1]!=1: return False
        i=nz[0][0]
        val=(a[1][0]-pc,a[1][1])
        if val[0]<0: return False
        val=L(*val)
        if i in sig:
            if not lin_beq(sig[i],val): return False
        else: sig[i]=val
    return True
def _tryrules(s,idxs):
    for j in idxs:
        lhs=s.rb.rules[j][0]
        if lhs[0]!=s.c[0] or lhs[1]!=s.c[1]: continue
        sig={}
        if not unify_side(lhs[2],s.c[2],sig) or not unify_side(lhs[3],s.c[3],sig): continue
        n=max(sig.keys())+1 if sig else 0
        sl=[sig.get(i,lin_var(i)) for i in range(n)]
        if apply_rule(s.rb.rules[j],sl,s.c) is None: continue
        s.app(j,sl); return True
    return False
Driver.tryrules=_tryrules
def _absorb_singles(s,left):
    changed=True
    while changed:
        changed=False
        q,dr,Ls,Rs=s.c
        A=Ls if left else Rs
        for p in range(len(A)):
            b,e=A[p]
            if len(b)>1 and not lin_isconst(e,0):
                k=len(b); ok=p+1+k<=len(A) and all(len(A[p+1+i][0])==1 and lin_isconst(A[p+1+i][1],1) and A[p+1+i][0][0]==b[i] for i in range(k))
                if ok:
                    s.emit_rw(left,p+1,'pack',k); s.emit_rw(left,p,'merge'); changed=True; break
                ok=p-k>=0 and all(len(A[p-k+i][0])==1 and lin_isconst(A[p-k+i][1],1) and A[p-k+i][0][0]==b[i] for i in range(k))
                if ok:
                    s.emit_rw(left,p-k,'pack',k); s.emit_rw(left,p-k,'merge'); changed=True; break
            if p+1<len(A) and A[p][0]==A[p+1][0] and len(A[p][0])==1:
                s.emit_rw(left,p,'merge'); changed=True; break
            if lin_isconst(e,0):
                s.emit_rw(left,p,'zdrop'); changed=True; break
Driver.absorb_singles=_absorb_singles
def _expose(s,left,p):
    s.emit_rw(left,p,'splitF'); s.emit_rw(left,p,'unpack')
Driver.expose=_expose
def _canon(s):
    s.absorb_singles(True); s.absorb_singles(False)
Driver.canon=_canon
def _absorb_singles2(s,left):
    def is1(seg,x=None): return len(seg[0])==1 and lin_isconst(seg[1],1) and (x is None or seg[0][0]==x)
    while True:
        q,dr,Ls,Rs=s.c
        A=Ls if left else Rs
        done=False
        for p in range(len(A)):
            if lin_isconst(A[p][1],0): s.emit_rw(left,p,'zdrop'); done=True; break
        if done: continue
        for p in range(len(A)):
            b,e=A[p]
            if len(b)>1:
                k=len(b)
                if p+1+k<=len(A) and all(is1(A[p+1+i],b[i]) for i in range(k)):
                    s.emit_rw(left,p+1,'pack',k); s.emit_rw(left,p,'merge'); done=True; break
                if p-k>=0 and all(is1(A[p-k+i],b[i]) for i in range(k)):
                    s.emit_rw(left,p-k,'pack',k); s.emit_rw(left,p-k,'merge'); done=True; break
                if p+1<len(A) and A[p+1][0]==b:
                    s.emit_rw(left,p,'merge'); done=True; break
        if done: continue
        for p in range(len(A)-1):
            if A[p][0]==A[p+1][0] and len(A[p][0])==1:
                s.emit_rw(left,p,'merge'); done=True; break
        if not done: return
Driver.absorb_singles=_absorb_singles2
