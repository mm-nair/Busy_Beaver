import sys
from collections import deque, defaultdict
sys.path.insert(0,'.')
from ctlclose import build, T, window, prod
from mod3R import runmod
kR=int(sys.argv[1]); MAXL=int(sys.argv[2]); CAP=int(sys.argv[3])
dR,nR,oR=build(prod(window(kR),runmod(3)))
predR=defaultdict(list)
for (q,a),q2 in dR.items(): predR[q2].append((q,a))
start=("",0,0,0)
par={start:None}; dq=deque([start]); hit=None
while dq:
    if len(par)>CAP: print("CAP reached"); sys.exit()
    c=dq.popleft(); L,s,h,r=c
    tr=T[(s,h)]
    if tr is None: hit=c; break
    w,d,ns=tr
    if d=='L':
        nxts=[(L[:-1],ns,int(L[-1]) if L else 0,dR[(r,w)])]
    else:
        L2=(L+str(w)).lstrip("0")
        if len(L2)>MAXL: continue
        nxts=[(L2,ns,b,r2) for (r2,b) in predR[r]]
    for t in nxts:
        if t not in par: par[t]=c; dq.append(t)
if not hit: print("no halt, explored",len(par)); sys.exit()
path=[]
while hit: path.append(hit); hit=par[hit]
path.reverse()
Tn={}
M='1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
for ii,g in enumerate(M.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; Tn[(ii,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
tape={}; pos=0; st=0; dev=None; written_after=set(); overrides={}; conflicts=0
for i,(L,s,h,r) in enumerate(path):
    cur=tape.get(pos,0)
    if h!=cur:
        if dev is None: dev=i; devsnap=(dict(tape),pos,st)
        if pos in written_after: conflicts+=1
        else: overrides[pos]=h
        tape[pos]=h
    tr=Tn[(st,tape.get(pos,0))]
    if tr is None: print("concrete replay halts at witness step",i); break
    w,d,ns=tr; tape[pos]=w
    if dev is not None: written_after.add(pos)
    pos+=d; st=ns
print("path len",len(path),"first deviation step",dev,"overrides",len(overrides),"conflicts",conflicts)
if dev is not None:
    t0,p0,s0=devsnap
    print("deviation pos",p0,"overrides at offsets",sorted(k-p0 for k in overrides))
    t1=dict(t0)
    for k,v in overrides.items(): t1[k]=v
    lo=min(t1); hi=max(t1)
    print("real    :", "".join(str(t0.get(k,0)) for k in range(lo,hi+1)))
    print("modified:", "".join(str(t1.get(k,0)) for k in range(lo,hi+1)), "head offset",p0-lo,"state","ABCDEF"[s0])
    tp=dict(t1); pp=p0; ss=s0
    for n in range(5000000):
        tr=Tn[(ss,tp.get(pp,0))]
        if tr is None: print("CONCRETE HALT after",n); break
        w,d,ns=tr; tp[pp]=w; pp+=d; ss=ns
    else: print("concrete modified config: no halt in 5e6")
