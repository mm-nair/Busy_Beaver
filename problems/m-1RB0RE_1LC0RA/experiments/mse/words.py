import itertools,sys
M=int(sys.argv[1]); out=[]
for L in range(1,M+1):
    for w in itertools.product('01',repeat=L):
        s=''.join(w)
        if any(L%p==0 and s==s[:p]*(L//p) for p in range(1,L)): continue
        out.append(s)
print(','.join(out))
