import sys
sys.path.insert(0,'.')
from y2cases import *
def vals(n): return list(range(n))+[("s",n)]
def first_ok(gen):
    for params in gen:
        cases=params[1]()
        bad=[c for c in cases if attempt(c)[0]!="ok"]
        print(params[0],"cases",len(cases),"bad",len(bad),bad[:4],flush=True)
        if not bad: return params[0]
import itertools
r1=first_ok(((("A",A,"C",C,"D",D),(lambda A=A,C=C,D=D:[("SEG",a,c,d) for a in vals(A) for c in vals(C) for d in vals(D)])) for A,C,D in [(1,1,1),(1,1,2),(1,2,2),(2,2,2),(1,1,4),(1,2,4),(2,2,4),(2,4,4),(4,4,4),(1,6,7),(8,6,7)]))
r2=first_ok(((("A",A,"K",K),(lambda A=A,K=K:[("ONES",a,k) for a in vals(A) for k in ([j for j in vals(K) if j!=0])])) for A,K in [(1,1),(1,2),(2,2),(1,4),(2,4),(4,4),(8,7)]))
r3=first_ok(((("A",A),(lambda A=A:[("ZZ",a) for a in vals(A)])) for A in [1,2,4,8]))
