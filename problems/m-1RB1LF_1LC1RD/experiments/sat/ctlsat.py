import sys, subprocess, itertools, os
def parse(s):
    rows=s.split('_'); T={}
    for i,r in enumerate(rows):
        for b in range(2):
            t=r[3*b:3*b+3]
            if t[2]=='-': T[(i,b)]=None
            else: T[(i,b)]=(int(t[0]),t[1],ord(t[2])-65)
    return T
def encode(M,nL,nR,path):
    T=parse(M); S=6
    nv=[0]; 
    def new():
        nv[0]+=1; return nv[0]
    dL={(p,a,p2):new() for p in range(nL) for a in range(2) for p2 in range(nL)}
    dR={(q,a,q2):new() for q in range(nR) for a in range(2) for q2 in range(nR)}
    acc={(p,s,a,q):new() for p in range(nL) for s in range(S) for a in range(2) for q in range(nR)}
    cl=[]
    for (n,d) in ((nL,dL),(nR,dR)):
        for p in range(n):
            for a in range(2):
                cl.append([d[(p,a,x)] for x in range(n)])
                for x in range(n):
                    for y in range(x+1,n): cl.append([-d[(p,a,x)],-d[(p,a,y)]])
        cl.append([d[(0,0,0)]])
    for (n,d) in ((nL,dL),(nR,dR)):
        for k in range(1,n):
            cl.append([d[(p,a,k)] for p in range(k) for a in range(2)])
    cl.append([acc[(0,0,0,0)]])
    for s in range(S):
        for a in range(2):
            tr=T[(s,a)]
            if tr is None:
                for p in range(nL):
                    for q in range(nR): cl.append([-acc[(p,s,a,q)]])
                continue
            b,dr,s2=tr
            for p in range(nL):
                for q in range(nR):
                    A=acc[(p,s,a,q)]
                    if dr=='R':
                        for a2 in range(2):
                            for q2 in range(nR):
                                for p2 in range(nL):
                                    cl.append([-A,-dR[(q2,a2,q)],-dL[(p,b,p2)],acc[(p2,s2,a2,q2)]])
                    else:
                        for a2 in range(2):
                            for p2 in range(nL):
                                for q2 in range(nR):
                                    cl.append([-A,-dL[(p2,a2,p)],-dR[(q,b,q2)],acc[(p2,s2,a2,q2)]])
    with open(path,'w') as f:
        f.write('p cnf %d %d\n'%(nv[0],len(cl)))
        for c in cl: f.write(' '.join(map(str,c))+' 0\n')
    return dL,dR,acc
def decode(sol,dL,dR,acc,nL,nR):
    tL={k[:2]:k[2] for k,v in dL.items() if sol.get(v)}
    tR={k[:2]:k[2] for k,v in dR.items() if sol.get(v)}
    A=[k for k,v in acc.items() if sol.get(v)]
    return tL,tR,A
def closure(M,tL,tR,nL,nR):
    T=parse(M)
    start=(0,0,0,0); seen={start}; st=[start]
    while st:
        p,s,a,q=st.pop()
        tr=T[(s,a)]
        if tr is None: return None
        b,dr,s2=tr
        nxt=[]
        if dr=='R':
            for a2 in range(2):
                for q2 in range(nR):
                    if tR[(q2,a2)]==q: nxt.append((tL[(p,b)],s2,a2,q2))
        else:
            for a2 in range(2):
                for p2 in range(nL):
                    if tL[(p2,a2)]==p: nxt.append((p2,s2,a2,tR[(q,b)]))
        for t in nxt:
            if t not in seen: seen.add(t); st.append(t)
    return seen
if __name__=='__main__':
    M=sys.argv[1]; nL=int(sys.argv[2]); nR=int(sys.argv[3]); solver=sys.argv[4] if len(sys.argv)>4 else 'kissat'
    tag='%s_%d_%d'%(M.replace('-','H'),nL,nR)
    cnf='prob_'+tag+'.dim'
    dL,dR,acc=encode(M,nL,nR,cnf)
    r=subprocess.run([solver,'-q',cnf],capture_output=True,text=True)
    out=r.stdout
    if 's SATISFIABLE' not in out:
        print('UNSAT/unknown',nL,nR,'rc',r.returncode, out.splitlines()[:1], r.stderr[-200:],flush=True); os.remove(cnf); sys.exit(1)
    sol={}
    for line in out.splitlines():
        if line.startswith('v '):
            for x in line[2:].split():
                x=int(x)
                if x: sol[abs(x)]=x>0
    tL,tR,A=decode(sol,dL,dR,acc,nL,nR)
    cl=closure(M,tL,tR,nL,nR)
    print('SAT',nL,nR,'acc',len(A),'closure',None if cl is None else len(cl))
    print('dL',[tL[(p,a)] for p in range(nL) for a in range(2)])
    print('dR',[tR[(q,a)] for q in range(nR) for a in range(2)])
    os.remove(cnf)
