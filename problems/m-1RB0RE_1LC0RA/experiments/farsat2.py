import sys,itertools,json
M=sys.argv[1]; nL=int(sys.argv[2]); nR=int(sys.argv[3]); out=sys.argv[4]
T={}
for i,g in enumerate(M.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2] in '-H' else (int(t[0]),t[1],ord(t[2])-65)
nv=0; vid={}
def v(*k):
    global nv
    if k not in vid: nv+=1; vid[k]=nv
    return vid[k]
cl=[]
for side,n in (('L',nL),('R',nR)):
    for i in range(n):
        for a in range(2):
            lits=[v(side,i,a,j) for j in range(n)]
            cl.append(lits)
            for x,y in itertools.combinations(lits,2): cl.append([-x,-y])
    cl.append([v(side,0,0,0)])
    for j in range(1,n):
        ts=[(i,a) for i in range(j) for a in range(2) if not (i==0 and a==0)]
        fl=[]
        for idx,(i,a) in enumerate(ts):
            f=v('F',side,j,idx); fl.append(f)
            cl.append([-f,v(side,i,a,j)])
            for (i2,a2) in ts[:idx]: cl.append([-f,-v(side,i2,a2,j)])
            cl.append([f,-v(side,i,a,j)]+[v(side,i2,a2,j) for (i2,a2) in ts[:idx]])
        cl.append(fl)
        if j>=2:
            tsp=[(i,a) for i in range(j-1) for a in range(2) if not (i==0 and a==0)]
            for idx in range(len(ts)):
                cl.append([-v('F',side,j,idx)]+[v('F',side,j-1,k) for k in range(min(idx,len(tsp)))])
cl.append([v('A',0,0,0,0)])
for l in range(nL):
    for s in range(6):
        for h in range(2):
            for r in range(nR):
                tr=T[(s,h)]; a=v('A',l,s,h,r)
                if tr is None: cl.append([-a]); continue
                w,d,ns=tr
                for l2 in range(nL):
                    for r2 in range(nR):
                        for b in range(2):
                            if d=='R': cl.append([-a,-v('L',l,w,l2),-v('R',r2,b,r),v('A',l2,ns,b,r2)])
                            else: cl.append([-a,-v('R',r,w,r2),-v('L',l2,b,l),v('A',l2,ns,b,r2)])
with open(out+'.cnf','w') as f:
    f.write(f"p cnf {nv} {len(cl)}\n")
    for c in cl: f.write(" ".join(map(str,c))+" 0\n")
json.dump({repr(k):x for k,x in vid.items()},open(out+'.vars','w'))
print("vars",nv,"clauses",len(cl))
