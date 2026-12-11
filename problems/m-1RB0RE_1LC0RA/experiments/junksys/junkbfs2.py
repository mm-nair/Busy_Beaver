import sys,collections,re,pickle
sys.path.insert(0,'.')
from junkfamily import rule
from rle import comp
MAXL=int(sys.argv[1]); LIM=int(sys.argv[2])
seen={"":None}; dq=collections.deque([""]); edges={}
while dq and len(seen)<LIM:
    J=dq.popleft(); edges[J]=[]
    for r in range(3):
        d=rule(r,J)
        if d is None: print("FAIL",r,comp(J) if J else '-'); edges[J].append((r,None)); continue
        J2=d[2]; edges[J].append((r,J2,d[0],d[1]))
        if len(J2)>MAXL: continue
        if J2 not in seen: seen[J2]=(J,r); dq.append(J2)
pickle.dump((seen,edges),open('junkbfs.pkl','wb'))
def toks(j):
    return re.findall(r"\(([01]+)\)\^(\d+)|([01]+)",comp(j))
sh=collections.defaultdict(list)
for j in seen:
    c=comp(j) if j else '-'
    s=re.sub(r"\^\d+","^*",c); params=tuple(int(x) for x in re.findall(r"\^(\d+)",c))
    sh[s].append(params)
for s,ps in sorted(sh.items(),key=lambda t:-len(t[1])):
    cols=list(zip(*ps)) if ps and ps[0] else []
    desc=[ (min(c),max(c),len(set(c))) for c in cols]
    print(len(ps),s,desc)
