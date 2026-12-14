import sys
from tables import parse, mirror, canon_from, table_key
def run_cfgs(T,start,N):
    tape={}; pos=0; st=start; seen={}
    for n in range(N):
        if tape:
            lo=min(min(tape),pos); hi=max(max(tape),pos)
        else: lo=hi=pos
        s="".join(str(tape.get(p,0)) for p in range(lo,hi+1)).strip("0")
        if s:
            first=min(p for p in range(lo,hi+1) if tape.get(p,0)); off=pos-first
        else: off=0
        key=(st,s,off)
        if key not in seen: seen[key]=n
        tr=T[st][tape.get(pos,0)]
        if tr is None: return seen,("halt",n)
        w,d,ns=tr; tape[pos]=w; pos+=1 if d=="R" else -1; st=ns
    return seen,("run",N)
def main(solved,hold,N):
    Th=parse(hold); target=table_key(solved)
    ks=[]
    for s0 in range(6):
        if canon_from(Th,s0)==canon_from(parse(solved),0) or canon_from(mirror(Th),s0)==canon_from(parse(solved),0): ks.append(s0)
    print("hold",hold,"solved",solved,"start states of solved run in hold table:",ks)
    A,ra=run_cfgs(Th,0,N)
    for s0 in ks:
        B,rb=run_cfgs(Th,s0,N)
        common=[(A[k],B[k],k[0],len(k[1])) for k in A if k in B]
        common.sort()
        print("  s0=",s0,"holdrun",ra,"solvedrun",rb,"common configs:",len(common),"first:",common[:3])
pairs=[l.split() for l in sys.stdin if l.strip()]
for solved,hold in pairs: main(solved,hold,int(sys.argv[1]))
