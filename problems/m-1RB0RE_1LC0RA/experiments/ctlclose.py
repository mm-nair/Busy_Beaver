import sys
M='1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
T={}
for i,g in enumerate(M.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2] in '-H' else (int(t[0]),t[1],ord(t[2])-65)
def build(delta_fn):
    states={0:None}; idx={}; key0=delta_fn(None,None)
    idx[key0]=0; order=[key0]; d={}
    i=0
    while i<len(order):
        k=order[i]
        for a in (0,1):
            k2=delta_fn(k,a)
            if k2 not in idx: idx[k2]=len(order); order.append(k2)
            d[(idx[k],a)]=idx[k2]
        i+=1
    assert d[(0,0)]==0, "blank not absorbing"
    return d,len(order),order
def closure(dL,nL,dR,nR,LIM=3000000):
    predL={}; predR={}
    for (q,a),q2 in dL.items(): predL.setdefault(q2,[]).append((q,a))
    for (q,a),q2 in dR.items(): predR.setdefault(q2,[]).append((q,a))
    start=(0,0,0,0); seen={start}; todo=[start]
    while todo:
        if len(seen)>LIM: return ("LIMIT",len(seen))
        l,s,h,r=todo.pop()
        tr=T[(s,h)]
        if tr is None: return ("HALT",len(seen))
        w,d,ns=tr
        if d=='R':
            nl=dL[(l,w)]
            for (r2,b) in predR.get(r,[]):
                t=(nl,ns,b,r2)
                if t not in seen: seen.add(t); todo.append(t)
        else:
            nr=dR[(r,w)]
            for (l2,b) in predL.get(l,[]):
                t=(l2,ns,b,nr)
                if t not in seen: seen.add(t); todo.append(t)
    return ("CLOSED",len(seen),seen)
def window(k):
    def f(st,a):
        if st is None: return (0,)*k
        return (st+(a,))[-k:] if k>0 else ()
    return f
def monitor(pattern_states):
    pass
def prod(f,g):
    def h(st,a):
        if st is None: return (f(None,None),g(None,None))
        return (f(st[0],a),g(st[1],a))
    return h
def reg10(st,a):
    if st is None: return 'z'
    tab={('z',0):'z',('z',1):'p1',('p1',0):'p10',('p1',1):'x',('p10',1):'p1',('p10',0):'x',('x',0):'x',('x',1):'x'}
    return tab[(st,a)]
def reg1(st,a):
    if st is None: return 'z'
    tab={('z',0):'z',('z',1):'o',('o',1):'o',('o',0):'x',('x',0):'x',('x',1):'x'}
    return tab[(st,a)]
if __name__=="__main__":
    for kL in range(0,7):
        for kR in range(0,7):
            for lm,lname in ((None,'win'),(reg10,'10mon')):
                fL=window(kL) if lm is None else prod(window(kL),lm)
                dL,nL,_=build(fL)
                dR,nR,_=build(window(kR))
                res=closure(dL,nL,dR,nR)
                if res[0]!="HALT": print(kL,kR,lname,res[:2],nL,nR)
    print("done")
