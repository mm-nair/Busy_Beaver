import sys
from collections import defaultdict
sys.path.insert(0,'.')
from ctlclose import build, window, prod, T
BOT=2
def poststar(dR,nR):
    predR=defaultdict(list)
    for (q,a),q2 in dR.items(): predR[q2].append((q,a))
    def rules_for(p,g):
        s,h,r=p
        tr=T[(s,h)]
        if tr is None: return None
        w,d,ns=tr
        out=[]
        if d=='R':
            for (r2,b) in predR[r]:
                out.append(((ns,b,r2),(w,g)))
        else:
            r2=dR[(r,w)]
            if g==BOT: out.append(((ns,0,r2),(BOT,)))
            else: out.append(((ns,g,r2),()))
        return out
    final='F'
    trans=defaultdict(set)
    epsT=defaultdict(set)
    rev=defaultdict(set)
    work=[]
    seen=set()
    def add(p,g,q):
        if (p,g,q) in seen: return
        seen.add((p,g,q)); work.append((p,g,q))
    start=(0,0,0)
    add(start,BOT,final)
    mids={}
    controls=set([start])
    while work:
        p,g,q=work.pop()
        if g=='e':
            epsT[p].add(q)
            for (g2,q2) in list(trans[q]): add(p,g2,q2)
            continue
        trans[p].add((g,q))
        for p0 in [x for x,qs in epsT.items() if p in qs]:
            add(p0,g,q)
        if isinstance(p,tuple) and len(p)==3 and p[0]!='m':
            controls.add(p)
            rs=rules_for(p,g)
            if rs is None:
                return ("HALTSTATE",p)
            for (p2,wd) in rs:
                controls.add(p2)
                if len(wd)==0: add(p2,'e',q)
                elif len(wd)==1: add(p2,wd[0],q)
                else:
                    m=('m',p2,wd[0])
                    add(p2,wd[0],m); add(m,wd[1],q)
    for c in controls:
        if c[0]==5 and c[1]==1: return ("HALT",c)
    return ("SAFE",len(seen),len(controls))
if __name__=="__main__":
    from no11 import mon, NO00
    for kR in range(0,9):
        for nm,fR in (('win',window(kR)),('no00',prod(window(kR),mon(*NO00)))):
            dR,nR,_=build(fR)
            print(nm,kR,nR,poststar(dR,nR),flush=True)
