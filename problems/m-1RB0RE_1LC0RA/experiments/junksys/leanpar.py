import sys,collections
sys.path.insert(0,'.')
from failin_lib import hubstep
from rle import comp
def parse(W):
    i=0;x=0
    while W[i:i+2]=='10': i+=2;x+=1
    y=0
    while W[i:i+1]=='1': i+=1;y+=1
    return x,y,W[i:].rstrip('0')
def y2(l,x=40):
    W=hubstep('10'*(x-1)+'11'+'0'+l)
    x2,y2_,J=parse(W); return (J[1:] if J else '')
def strip(l):
    j=0
    while l[j:j+1]=='1': j+=1
    return l[j+1:].rstrip('0') if j<len(l) else ''
def levels(l):
    out=[];i=0
    while i<len(l):
        m=0
        while l[i:i+2]=='10': m+=1;i+=2
        j=0
        while l[i:i+1]=='1': j+=1;i+=1
        out.append((m,j)); i+=1
    if out and out[-1][1]==1: out[-1]=(out[-1][0]+1,0)
    return out
par={'':None}; dq=collections.deque(['']); found=0
while dq and len(par)<int(sys.argv[1]):
    l=dq.popleft()
    for op,n in (('strip',strip(l)),('y2',y2(l))):
        if len(n)>200 or n in par: continue
        par[n]=(l,op); dq.append(n)
        L=levels(n)
        if len(L)>=2 and L[1][1]%3==2 and L[1][1]>=5 and found<3:
            found+=1; chain=[]; k=n
            while k is not None: chain.append(k); k=par[k][0] if par[k] else None
            print("FOUND level2 j=",L[1][1])
            for c in reversed(chain): print("   ",par[c][1] if par[c] else 'start', comp(c) if c else '-', levels(c))
