import sys
from h116 import nxt
from collections import Counter
def inI(s):
    if s is None: return False
    if s[0]=="C0":
        _,a,b=s
        return a%2==0
    _,a,b,c=s
    return a%2==0 and c%2==1 and not (a==0 and b==1)
N=int(sys.argv[1])
bad=[]
for a in range(0,N,2):
    for b in range(N):
        for s in [("C0",a,b)]+[("C1",a,b,c) for c in range(1,N,2)]:
            if not inI(s): continue
            t=nxt(s)
            if not inI(t): bad.append((s,t))
print(len(bad))
print(Counter((x[0][0], None if x[1] is None else x[1][0]) for x in bad))
for x in bad[:40]: print(x)
