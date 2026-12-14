import sys
from collections import Counter
sys.set_int_max_str_digits(0)
def v2(x):
    return (x & -x).bit_length()-1
a,L,X=1,[],0
N=int(sys.argv[1]); c=Counter(); rec=[]
for n in range(N):
    v=v2(X+5); c[v]+=1
    if v>=6: rec.append((n,v,X.bit_length()))
    if X%2==0:
        k=X//2
        if L: a,L,X=L[-1]+2,L[:-1],a+3*k+3
        else: a,L,X=1,L,a+3*k+3
    else:
        k=X//2
        if k==0: a,X=a+2,2
        elif k==1: print("HALT",n); break
        else: L=L+[a+2*k]; a,X=2,k-2
print(sorted(c.items())[:20])
print("eras with v2(X+5)>=6 (n,v,bits):",rec[:40], len(rec))
print("final bits",X.bit_length(),"|L|",len(L))
