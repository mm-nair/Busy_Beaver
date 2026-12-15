from explore import step_from
import random, itertools
def absP(P):
    out=[]; i=0
    while i<len(P):
        if P[i]==2:
            j=i
            while j<len(P) and P[j]==2: j+=1
            out.append('2^%s'%('e' if (j-i)%2==0 else 'o')); i=j
        else:
            x=P[i]
            out.append('3k' if (x%3==0 and x>=6) else str(x)); i+=1
    return tuple(out)
def concretize(shape,rnd):
    P=[]
    for tok in shape:
        if tok=='2^e': P+= [2]*(2*rnd.randint(1,3))
        elif tok=='2^o': P+= [2]*(2*rnd.randint(0,3)+1)
        elif tok=='3k': P.append(3*rnd.randint(2,5))
        else: P.append(int(tok))
    return P
def nexthub(P,m,t):
    runs=P+[2]*m+[3*t+35]
    kind='R'; cur=runs
    for it in range(60):
        r=step_from(kind,cur,maxsteps=80_000_000)
        if r[0] in ('HALT','TIMEOUT'): return r[0]
        (kind,cur),n=r; cur=list(cur)
        if kind=='R' and cur[-1]>=35 and cur[-1]%3==2:
            body=cur[:-1]; mm=0
            while mm<len(body) and body[len(body)-1-mm]==2: mm+=1
            Pn=body[:len(body)-mm]
            if Pn and Pn[-1] in (5,8) and mm==1: continue
            if Pn and Pn[-1] not in (2,) : return (Pn,mm,(cur[-1]-35)//3)
            if not Pn: return (Pn,mm,(cur[-1]-35)//3)
    return 'NOHUB'
rnd=random.Random(5)
start=[('3',),('3k',),('3k','3'),('3','2^o','5','3'),('3','2^e','5','3'),('3','2^o','8'),('3','2^e','8')]
seen=set(start); queue=list(start); edges={}
while queue:
    sh=queue.pop(0)
    outs=set()
    for mcase in (0,1):
        for trial in range(4):
            P=concretize(sh,rnd); t=rnd.randint(0,10)
            h=nexthub(P,mcase,t)
            if isinstance(h,str): outs.add(h); continue
            Pn,mm,tt=h; a=absP(Pn); outs.add((mcase,a,'m%s'%('e' if mm%2==0 else 'o')))
            if a not in seen: seen.add(a); queue.append(a)
    edges[sh]=outs
    print(sh,'->',sorted(map(str,outs)),flush=True)
    if len(seen)>40: print('TOO MANY'); break
print(len(seen),'shapes')
