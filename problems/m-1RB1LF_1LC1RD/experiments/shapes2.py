import sys, collections
def compress(t):
    out=[]; i=0; n=len(t)
    while i<n:
        best=None
        for p in range(1,7):
            w=t[i:i+p]
            if len(w)<p: break
            r=1
            while t[i+r*p:i+(r+1)*p]==w: r+=1
            if r>=3 and (best is None or r*p>best[1]*best[0]): best=(p,r)
        if best:
            p,r=best; out.append('('+t[i:i+p]+')*'); i+=p*r
        else: out.append(t[i]); i+=1
    return ''.join(out)
shapes=collections.Counter(); lines=0
for line in sys.stdin:
    if not line.startswith(('L ','R ')): print(line.strip()); continue
    side,st,tape=line.split()
    shapes[side+st+':'+compress(tape)]+=1; lines+=1
print('records',lines,'distinct',len(shapes))
for k,v in shapes.most_common(int(sys.argv[1]) if len(sys.argv)>1 else 0): print(v,k[:150])
