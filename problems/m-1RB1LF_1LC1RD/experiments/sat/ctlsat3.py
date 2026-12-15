import sys, subprocess, os
from ctlsat import parse, decode
def concrete(M,N):
    T=parse(M); tape={}; pos=0; st=0
    for n in range(N):
        b=tape.get(pos,0); w,d,ns=T[(st,b)]; tape[pos]=w; pos+=(1 if d=='R' else -1); st=ns
    ks=[k for k,v in tape.items() if v]; lo=min(ks+[pos]); hi=max(ks+[pos])
    left=[tape.get(i,0) for i in range(lo,pos)]
    right=[tape.get(i,0) for i in range(hi,pos,-1)]
    return left,st,tape.get(pos,0),right
def encode(M,nL,nR,N0,path):
    T=parse(M); S=6
    nv=[0]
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
        par={}
        for k in range(1,n):
            for j in range(2*k):
                par[(k,j)]=new()
            cl.append([par[(k,j)] for j in range(2*k)])
            for j in range(2*k):
                for j2 in range(j+1,2*k): cl.append([-par[(k,j)],-par[(k,j2)]])
                pj,aj=divmod(j,2)
                cl.append([-par[(k,j)],d[(pj,aj,k)]])
                for j2 in range(j):
                    p2,a2=divmod(j2,2)
                    cl.append([-par[(k,j)],-d[(p2,a2,k)]])
        for k in range(1,n-1):
            for j in range(2*k):
                for j2 in range(2*(k+1)):
                    if j2<j: cl.append([-par[(k,j)],-par[(k+1,j2)]])
    left,s0,a0,right=concrete(M,N0)
    ends=[]
    for (n,d,w) in ((nL,dL,left),(nR,dR,right)):
        ch=[[new() for _ in range(n)] for _ in range(len(w)+1)]
        cl.append([ch[0][0]])
        for i,x in enumerate(w):
            for p in range(n):
                for p2 in range(n):
                    cl.append([-ch[i][p],-d[(p,x,p2)],ch[i+1][p2]])
        ends.append(ch[-1])
    for pL in range(nL):
        for pR in range(nR):
            cl.append([-ends[0][pL],-ends[1][pR],acc[(pL,s0,a0,pR)]])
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
if __name__=='__main__':
    M=sys.argv[1]; nL=int(sys.argv[2]); nR=int(sys.argv[3]); N0=int(sys.argv[4]); solver=sys.argv[5]
    tag='%s_%d_%d_%d'%(M.replace('-','H'),nL,nR,N0)
    cnf='probsb_'+tag+'.dim'
    dL,dR,acc=encode(M,nL,nR,N0,cnf)
    r=subprocess.run([solver,'-q',cnf],capture_output=True,text=True)
    out=r.stdout
    if 's SATISFIABLE' not in out:
        print('UNSAT/unknown',nL,nR,N0,'rc',r.returncode,out.splitlines()[:1],flush=True); os.remove(cnf); sys.exit(1)
    sol={}
    for line in out.splitlines():
        if line.startswith('v '):
            for x in line[2:].split():
                x=int(x)
                if x: sol[abs(x)]=x>0
    tL,tR,A=decode(sol,dL,dR,acc,nL,nR)
    print('SAT',nL,nR,N0,'acc',len(A))
    print('dL',[tL[(p,a)] for p in range(nL) for a in range(2)])
    print('dR',[tR[(q,a)] for q in range(nR) for a in range(2)])
    os.remove(cnf)
