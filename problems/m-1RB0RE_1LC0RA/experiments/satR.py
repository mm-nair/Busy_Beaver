import sys,itertools,pickle
sys.path.insert(0,'.')
from ctlclose import build, window, prod, T
from no11 import mon
LEX=({('z',0):'z',('z',1):'a',('a',0):'b',('b',1):'a',('b',0):'c'},'z')
kL=int(sys.argv[1]); nR=int(sys.argv[2]); out=sys.argv[3]
dL,nL,oL=build(prod(window(kL),mon(*LEX)))
nv=0; vid={}
def v(*k):
    global nv
    if k not in vid: nv+=1; vid[k]=nv
    return vid[k]
cl=[]
n=nR
for i in range(n):
    for a in range(2):
        lits=[v('R',i,a,j) for j in range(n)]; cl.append(lits)
        for x,y in itertools.combinations(lits,2): cl.append([-x,-y])
cl.append([v('R',0,0,0)])
for j in range(1,n):
    ts=[(i,a) for i in range(j) for a in range(2) if not (i==0 and a==0)]
    fl=[]
    for idx,(i,a) in enumerate(ts):
        f=v('F',j,idx); fl.append(f)
        cl.append([-f,v('R',i,a,j)])
        for (i2,a2) in ts[:idx]: cl.append([-f,-v('R',i2,a2,j)])
        cl.append([f,-v('R',i,a,j)]+[v('R',i2,a2,j) for (i2,a2) in ts[:idx]])
    cl.append(fl)
    if j>=2:
        tsp=[(i,a) for i in range(j-1) for a in range(2) if not (i==0 and a==0)]
        for idx in range(len(ts)):
            cl.append([-v('F',j,idx)]+[v('F',j-1,k) for k in range(min(idx,len(tsp)))])
predL={}
for (q,a),q2 in dL.items(): predL.setdefault(q2,[]).append((q,a))
cl.append([v('A',0,0,0,0)])
for l in range(nL):
    for s in range(6):
        for h in range(2):
            for r in range(n):
                tr=T[(s,h)]; a=v('A',l,s,h,r)
                if tr is None: cl.append([-a]); continue
                w,d,ns=tr
                if d=='R':
                    l2=dL[(l,w)]
                    for r2 in range(n):
                        for b in range(2):
                            cl.append([-a,-v('R',r2,b,r),v('A',l2,ns,b,r2)])
                else:
                    for r2 in range(n):
                        for (l2,b) in predL.get(l,[]):
                            cl.append([-a,-v('R',r,w,r2),v('A',l2,ns,b,r2)])
with open(out+'.cnf','w') as f:
    f.write(f"p cnf {nv} {len(cl)}\n")
    for c in cl: f.write(" ".join(map(str,c))+" 0\n")
pickle.dump((kL,dL,nL,oL,vid),open(out+'.meta','wb'))
print("nL",nL,"vars",nv,"clauses",len(cl))
