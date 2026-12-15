import sys, subprocess, os
from ctlsat import parse
from ctlsat2 import concrete
def debruijn(k, modrun=0):
    init=((),0)
    def step(st,x):
        bits,rm=st
        if not bits and x==0: return init
        if modrun:
            if bits and bits[-1]==x: rm=(rm+1)%modrun
            else: rm=1%modrun
        bits=(bits+(x,))[-k:]
        return (bits,rm)
    idx={init:0}; order=[init]; table=[]; i=0
    while i<len(order):
        st=order[i]; row=[]
        for x in (0,1):
            t=step(st,x)
            if t not in idx: idx[t]=len(order); order.append(t)
            row.append(idx[t])
        table.append(row); i+=1
    return table
def solve(M,n,fixed,fixside,N0,solver,tag):
    T=parse(M); S=6; F=len(fixed)
    nv=[0]
    def new():
        nv[0]+=1; return nv[0]
    d={(p,a,p2):new() for p in range(n) for a in range(2) for p2 in range(n)}
    cl=[]
    for p in range(n):
        for a in range(2):
            cl.append([d[(p,a,x)] for x in range(n)])
            for x in range(n):
                for y in range(x+1,n): cl.append([-d[(p,a,x)],-d[(p,a,y)]])
    cl.append([d[(0,0,0)]])
    par={}
    for k in range(1,n):
        for j in range(2*k): par[(k,j)]=new()
        cl.append([par[(k,j)] for j in range(2*k)])
        for j in range(2*k):
            for j2 in range(j+1,2*k): cl.append([-par[(k,j)],-par[(k,j2)]])
            pj,aj=divmod(j,2); cl.append([-par[(k,j)],d[(pj,aj,k)]])
            for j2 in range(j):
                p2,a2=divmod(j2,2); cl.append([-par[(k,j)],-d[(p2,a2,k)]])
    for k in range(1,n-1):
        for j in range(2*k):
            for j2 in range(2*(k+1)):
                if j2<j: cl.append([-par[(k,j)],-par[(k+1,j2)]])
    acc={}
    def A(pf,s,a,qx):
        key=(pf,s,a,qx)
        if key not in acc: acc[key]=new()
        return acc[key]
    pred=[[[] for _ in range(2)] for _ in range(F)]
    for q in range(F):
        for a in range(2): pred[fixed[q][a]][a].append(q)
    for s in range(S):
        for a in range(2):
            tr=T[(s,a)]
            for p in range(n):
                for q in range(F):
                    if tr is None: cl.append([-A(p,s,a,q)]); continue
                    b,dr,s2=tr
                    toward_fixed = (dr=='R')==(fixside=='R')
                    if toward_fixed:
                        for a2 in range(2):
                            for q2 in pred[q][a2]:
                                for p2 in range(n):
                                    cl.append([-A(p,s,a,q),-d[(p,b,p2)],A(p2,s2,a2,q2)])
                    else:
                        q2=fixed[q][b]
                        for a2 in range(2):
                            for p2 in range(n):
                                cl.append([-A(p,s,a,q),-d[(p2,a2,p)],A(p2,s2,a2,q2)])
    left,s0,a0,right=concrete(M,N0)
    freew,fixw=(left,right) if fixside=='R' else (right,left)
    qf=0
    for x in fixw: qf=fixed[qf][x]
    ch=[[new() for _ in range(n)] for _ in range(len(freew)+1)]
    cl.append([ch[0][0]])
    for i,x in enumerate(freew):
        for p in range(n):
            for p2 in range(n): cl.append([-ch[i][p],-d[(p,x,p2)],ch[i+1][p2]])
    for p in range(n): cl.append([-ch[-1][p],A(p,s0,a0,qf)])
    cnf='fix_%s.dim'%tag
    with open(cnf,'w') as f:
        f.write('p cnf %d %d\n'%(nv[0],len(cl)))
        for c in cl: f.write(' '.join(map(str,c))+' 0\n')
    r=subprocess.run([solver,'-q',cnf],capture_output=True,text=True)
    os.remove(cnf)
    if 's SATISFIABLE' not in r.stdout: return None,len(cl)
    sol=set()
    for line in r.stdout.splitlines():
        if line.startswith('v '):
            for x in line[2:].split():
                x=int(x)
                if x>0: sol.add(x)
    tab=[[next(p2 for p2 in range(n) if d[(p,a,p2)] in sol) for a in range(2)] for p in range(n)]
    return tab,len(cl)
if __name__=='__main__':
    M=sys.argv[1]; n=int(sys.argv[2]); k=int(sys.argv[3]); modrun=int(sys.argv[4]); fixside=sys.argv[5]; N0=int(sys.argv[6])
    fixed=debruijn(k,modrun)
    tab,ncl=solve(M,n,fixed,fixside,N0,'./mysat10','%d_%d_%d_%s_%d'%(n,k,modrun,fixside,N0))
    print('n',n,'k',k,'mod',modrun,'fix',fixside,'|F|',len(fixed),'clauses',ncl,'RESULT',tab)
