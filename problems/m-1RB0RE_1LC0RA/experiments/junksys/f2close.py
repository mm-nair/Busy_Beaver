import sys,random
sys.path.insert(0,'.')
from failin_lib import hubstep
from rle import comp
def parse(W):
    i=0;x=0
    while W[i:i+2]=='10': i+=2;x+=1
    y=0
    while W[i:i+1]=='1': i+=1;y+=1
    return x,y,W[i:].rstrip('0')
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
def inF2(l):
    L=levels(l)
    if len(L)>2: return False
    if len(L)>=1 and L[0][1]==1: return False
    if len(L)==2 and L[1][1] in (1,): return False
    return True
if __name__!="__main__": raise SystemExit
random.seed(int(sys.argv[1])); bad=0
for t in range(int(sys.argv[2])):
    m1=random.choice([0,1,2,3,random.randint(0,30)]); j1=random.choice([0,2,3,4,5,random.randint(3,40)])
    m2=random.choice([0,1,2,random.randint(0,30)]); j2=random.choice([0,2,3,4,5,random.randint(3,40)])
    l='10'*m1+'1'*j1+'0'+'10'*m2+'1'*j2
    l=l.rstrip('0')
    if not inF2(l): continue
    x=random.randint(8,40)
    W=hubstep('10'*(x-1)+'11'+'0'+l)
    if W is None: print("HALT/NORET",l); bad+=1; continue
    x2,y2,J=parse(W); l2=J[1:] if J else ''
    if not inF2(l2):
        bad+=1
        if bad<20: print("OUT",(m1,j1,m2,j2),comp(l) if l else '-','->',comp(l2),levels(l2))
print("bad",bad)
