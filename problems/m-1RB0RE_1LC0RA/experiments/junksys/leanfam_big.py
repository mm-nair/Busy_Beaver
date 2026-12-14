import sys,re,collections
sys.path.insert(0,'.')
from failin_lib import hubstep
from rle import comp
def parse(W):
    i=0;x=0
    while W[i:i+2]=='10': i+=2;x+=1
    y=0
    while W[i:i+1]=='1': i+=1;y+=1
    return x,y,W[i:].rstrip('0')
def y2(l,x):
    W=hubstep('10'*(x-1)+'11'+'0'+l)
    if W is None: return None
    x2,y2_,J=parse(W)
    return x2+1,y2_,(J[1:] if J else '')
def strip(l):
    j=0
    while l[j:j+1]=='1': j+=1
    return j,l[j+1:].rstrip('0') if j<len(l) else ''
MAXL=int(sys.argv[1]); LIM=int(sys.argv[2])
seen={'':0}; dq=collections.deque(['']); y2set=set(); bad=0
while dq and len(seen)<LIM:
    l=dq.popleft()
    nxt=[]
    j,l1=strip(l); nxt.append(l1)
    r=y2(l,40)
    if r is None: print("BAD",l); bad+=1; continue
    r2=y2(l,41)
    if r2[2]!=r[2]: print("XDEP",comp(l)); 
    y2set.add(l); nxt.append(r[2])
    for n in nxt:
        if len(n)<=MAXL and n not in seen: seen[n]=1; dq.append(n)
print("words",len(seen),"open",len(dq),"bad",bad)
sh=collections.Counter(re.sub(r"\^\d+","^*",comp(l)) if l else '-' for l in seen)
for s,c in sh.most_common(): print(c,s)
print("PARAMS")
P=collections.defaultdict(list)
for l in seen:
    c=comp(l) if l else '-'
    P[re.sub(r"\^\d+","^*",c)].append(tuple(int(v) for v in re.findall(r"\^(\d+)",c)))
for s,ps in sorted(P.items(),key=lambda t:-len(t[1])):
    cols=list(zip(*ps)) if ps and ps[0] else []
    print(len(ps),s,[sorted(set(c))[:6]+(['..',max(c)] if len(set(c))>6 else []) for c in cols])
import pickle; pickle.dump(seen,open('leanfam_big.pkl','wb'))
