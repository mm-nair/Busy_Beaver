import sys,subprocess,itertools,os,time,tempfile
def parse(s):
    t={}
    for q,part in enumerate(s.split('_')):
        for b in range(2):
            w,d,n=part[3*b],part[3*b+1],part[3*b+2]
            t[(q,b)]=None if w=='-' else (int(w),1 if d=='R' else -1,ord(n)-65)
    return t

def build(tm,m):
    t=parse(tm)
    nv=[0]
    def new():
        nv[0]+=1;return nv[0]
    D=[[[new() for y in range(m)] for x in range(m)] for b in range(2)]
    Acc=[[[new() for c in range(m)] for a in range(m)] for q in range(6)]
    cl=[]
    for b in range(2):
        for x in range(m):
            cl.append([D[b][x][y] for y in range(m)])
            for y in range(m):
                for z in range(y+1,m):
                    cl.append([-D[b][x][y],-D[b][x][z]])
    cl.append([D[0][0][0]])
    cl.append([Acc[0][0][0]])
    T={}
    def getT(w,c):
        if (w,c) in T: return T[(w,c)]
        V=[[new() for r in range(m)] for x in range(m)]
        for x in range(m):
            for z in range(m):
                for r in range(m):
                    cl.append([-D[w][x][z],-D[c][z][r],V[x][r]])
        T[(w,c)]=V
        return V
    for (q,b),v in t.items():
        X1=[[new() for x in range(m)] for a in range(m)]
        for a in range(m):
            for s in range(m):
                for x in range(m):
                    cl.append([-Acc[q][a][s],-D[b][x][s],X1[a][x]])
        if v is None:
            for a in range(m):
                for x in range(m):
                    cl.append([-X1[a][x]])
            continue
        w,d,q2=v
        if d==1:
            for a in range(m):
                for x in range(m):
                    for a2 in range(m):
                        cl.append([-X1[a][x],-D[w][a][a2],Acc[q2][a2][x]])
        else:
            for c in range(2):
                X2=[[new() for x in range(m)] for y in range(m)]
                for a in range(m):
                    for y in range(m):
                        for x in range(m):
                            cl.append([-X1[a][x],-D[c][y][a],X2[y][x]])
                V=getT(w,c)
                for y in range(m):
                    for x in range(m):
                        for r in range(m):
                            cl.append([-X2[y][x],-V[x][r],Acc[q2][y][r]])
    return nv[0],cl,D,Acc

def solve(tm,m,timeout,out=None):
    nv,cl,D,Acc=build(tm,m)
    fn=(out or os.path.join(tempfile.gettempdir(),f"far_{os.getpid()}"))+".cnf"
    with open(fn,'w') as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl: f.write(' '.join(map(str,c))+' 0\n')
    t0=time.time()
    try:
        r=subprocess.run(['kissat','-q',f'--time={timeout}',fn],capture_output=True,text=True,timeout=timeout+30)
    except subprocess.TimeoutExpired:
        os.remove(fn);return 'TIMEOUT',None
    os.remove(fn)
    outt=r.stdout
    if 's SATISFIABLE' in outt:
        vals=set()
        for line in outt.splitlines():
            if line.startswith('v'):
                for tok in line.split()[1:]:
                    v=int(tok)
                    if v>0: vals.add(v)
        delta=[[next(y for y in range(m) if D[b][x][y] in vals) for x in range(m)] for b in range(2)]
        acc={(q,a,c) for q in range(6) for a in range(m) for c in range(m) if Acc[q][a][c] in vals}
        return 'SAT',(delta,acc)
    if 's UNSATISFIABLE' in outt: return 'UNSAT',None
    return 'UNKNOWN',None

def verify(tm,m,delta,acc0):
    t=parse(tm)
    pre=[[ [x for x in range(m) if delta[b][x]==y] for y in range(m)] for b in range(2)]
    seen=set([(0,0,0)]);stack=[(0,0,0)]
    while stack:
        q,a,s=stack.pop()
        for b in range(2):
            xs=pre[b][s]
            if not xs: continue
            v=t[(q,b)]
            if v is None: return False,('halt-reachable',q,a,s)
            w,d,q2=v
            for x in xs:
                if d==1:
                    n=(q2,delta[w][a],x)
                    if n not in seen: seen.add(n);stack.append(n)
                else:
                    for c in range(2):
                        for y in pre[c][a]:
                            n=(q2,y,delta[c][delta[w][x]])
                            if n not in seen: seen.add(n);stack.append(n)
    return True,seen

if __name__=='__main__':
    tm=sys.argv[1];ms=[int(x) for x in sys.argv[2].split(',')];to=int(sys.argv[3])
    for m in ms:
        t0=time.time()
        r,res=solve(tm,m,to)
        print(tm,m,r,f"{time.time()-t0:.1f}s",flush=True)
        if r=='SAT':
            delta,acc=res
            ok,info=verify(tm,m,delta,acc)
            print('VERIFIED' if ok else 'VERIFY-FAIL',len(info) if ok else info)
            print('delta0',delta[0]);print('delta1',delta[1])
            break
