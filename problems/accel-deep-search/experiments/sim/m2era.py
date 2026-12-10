import sys
from collections import Counter
from m2 import scan
def era(a,L,X):
    if X%2==0:
        k=X//2
        if L: return (L[-1]+2, L[:-1], a+3*k+3)
        return (1, L, a+3*k+3)
    k=X//2
    if k==0: return (a+2,L,2)
    if k==1: return None
    return (2, L+[a+2*k], k-2)
s=(1,[],0); N=int(sys.argv[1])
small=Counter(); res=Counter(); mxL=0
for n in range(N):
    a,L,X=s
    if X<=40: small[X]+=1
    res[(a%4,X%4)]+=1
    s=era(a,list(L),X)
    if s is None: print("HALT era",n); break
    mxL=max(mxL,len(s[1]))
print("small X counts",sorted(small.items()))
print("(a%4,X%4)",sorted(res.items()))
print("final",s[0],len(s[1]),s[2],"maxL",mxL)
