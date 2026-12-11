import sys
from h116 import nxt
s=("C0",0,3); N=int(sys.argv[1])
from collections import Counter
par=Counter(); cs=Counter(); trans=Counter(); prevfam=None; runs=[]; runlen=0
for i in range(N):
    if s[0]=="C0": par[("C0",s[1]%2,s[2]%2)]+=1
    else: par[("C1",s[1]%2,s[2]%2,s[3]%2)]+=1; cs[s[3]]+=1
    fam=s[0]
    if fam!=prevfam:
        if prevfam is not None: runs.append((prevfam,runlen, i))
        runlen=0
    runlen+=1; prevfam=fam
    t=nxt(s)
    if t is None: print("HALT",i,s); break
    s=t
print("parities",dict(par))
print("c values (top)",cs.most_common(12), "distinct",len(cs))
print("first family runs",runs[:30])
print("num runs",len(runs))
