import sys,random
sys.path.insert(0,'.')
from failin_lib import hubstep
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
def inG2(l):
    L=levels(l)
    for i,(m,j) in enumerate(L):
        if j==1: return False
        if i>=2 and j==2 and m<5: return False
    return True
def parse(W):
    i=0;x=0
    while W[i:i+2]=='10': i+=2;x+=1
    y=0
    while W[i:i+1]=='1': i+=1;y+=1
    return x,y,W[i+1:].rstrip('0')
def y2(l,x=60):
    W=hubstep('10'*(x-1)+'110'+l)
    if W is None: return None
    return parse(W)[2]
def strip(l):
    j=0
    while l[j:j+1]=='1': j+=1
    return l[j+1:].rstrip('0') if j<len(l) else ''
def rand_g2():
    lv=[(random.randint(0,9),random.choice([0,2,3,4,5,6,8]))]
    lv.append((random.randint(0,9),random.choice([0,2,2,3,4,5,8])))
    for _ in range(random.randint(0,4)):
        j=random.choice([0,2,2,3,4,5,8]); m=random.randint(5,9) if j==2 else random.randint(0,9)
        lv.append((m,j))
    return '0'.join('10'*m+'1'*j for m,j in lv).rstrip('0')
random.seed(int(sys.argv[1])); bad=0; n=0
for t in range(int(sys.argv[2])):
    l=rand_g2()
    if not inG2(l): continue
    for op in range(8):
        l2=strip(l) if random.random()<0.4 else y2(l)
        if l2 is None: print("HALT/NORET",l); bad+=1; break
        n+=1
        if not inG2(l2):
            bad+=1
            if bad<12: print("OUT",levels(l),"->",levels(l2))
            break
        l=l2
print("ops",n,"bad",bad)
