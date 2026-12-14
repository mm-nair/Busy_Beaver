import pickle,sys,re,collections
from fractions import Fraction as F
sys.path.insert(0,'.')
from rle import comp
seen,edges=pickle.load(open('junkbfs.pkl','rb'))
def sh(j):
    c=comp(j) if j else '-'
    return re.sub(r"\^\d+","^*",c), tuple(int(x) for x in re.findall(r"\^(\d+)",c))
groups=collections.defaultdict(list)
for j,es in edges.items():
    s,p=sh(j)
    for e in es:
        if e[1] is None: continue
        s2,p2=sh(e[1])
        groups[(s,e[0],s2)].append((p,p2,e[2],e[3]))
import itertools
def fit(rows,k):
    n=len(rows[0][0])
    out=[]
    for i in range(k):
        cands=[]
        for d in range(n):
            for coef in (1,-1,0):
                vals=set(r[1][i]-coef*r[0][d] for r in rows)
                if len(vals)==1: cands.append((coef,d,vals.pop()))
        if not n:
            vals=set(r[1][i] for r in rows)
            cands=[(0,0,vals.pop())] if len(vals)==1 else []
        out.append(cands[0] if cands else None)
    return out
for (s,r,s2),rows in sorted(groups.items()):
    k=len(rows[0][1]); n=len(rows[0][0])
    f=fit(rows,k) if rows else None
    cs=set((str(x[2]),str(x[3])) for x in rows)
    rng=[(min(x[0][d] for x in rows),max(x[0][d] for x in rows)) for d in range(n)]
    desc=['%s'%('p%d%+d'%(c[1],c[2]) if c and c[0]==1 else ('-p%d%+d'%(c[1],c[2]) if c and c[0]==-1 else (str(c[2]) if c else '?'))) for c in f]
    cdesc=set(c for _,c in cs) if len(cs)<4 else '%d consts'%len(cs)
    print(f"{s:28s} r{r} -> {s2:28s} n={len(rows):5d} in{rng} out{desc} c={cdesc}")
