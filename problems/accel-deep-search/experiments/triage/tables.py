import sys
from collections import defaultdict
def parse(s):
    T=[]
    for grp in s.split("_"):
        row=[]
        for b in range(2):
            t=grp[3*b:3*b+3]
            row.append(None if t[2] in "-HZ" else (int(t[0]),t[1],ord(t[2])-65))
        T.append(row)
    return T
def fmt(T):
    out=[]
    for row in T:
        s=""
        for tr in row: s+="---" if tr is None else f"{tr[0]}{tr[1]}{chr(65+tr[2])}"
        out.append(s)
    return "_".join(out)
def mirror(T):
    return [[None if tr is None else (tr[0],"L" if tr[1]=="R" else "R",tr[2]) for tr in row] for row in T]
def canon_from(T,start):
    order=[start]; i=0
    while i<len(order):
        for tr in T[order[i]]:
            if tr and tr[2] not in order: order.append(tr[2])
        i+=1
    for q in range(len(T)):
        if q not in order: order.append(q)
    m={q:i for i,q in enumerate(order)}
    U=[None]*len(T)
    for q in range(len(T)):
        U[m[q]]=[None if tr is None else (tr[0],tr[1],m[tr[2]]) for tr in T[q]]
    if U[0][0] and U[0][0][1]=="L": U=mirror(U)
    return fmt(U)
def table_key(s):
    T=parse(s)
    keys=[]
    for st in range(len(T)):
        keys.append(canon_from(T,st)); keys.append(canon_from(mirror(T),st))
    return min(keys)
if __name__=="__main__":
    hold=[l.strip() for l in open(sys.argv[1]) if l.strip()]
    groups=defaultdict(list)
    for h in hold: groups[table_key(h)].append(h)
    multi={k:v for k,v in groups.items() if len(v)>1}
    print(len(hold),"holdouts,",len(groups),"tables,",len(multi),"tables with >1 start state")
    for k,v in sorted(multi.items(),key=lambda kv:-len(kv[1])):
        print(len(v)," ".join(v))
    for t in ["1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---","1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---"]:
        k=table_key(t); print("SILAS",t,"->",groups.get(k))
