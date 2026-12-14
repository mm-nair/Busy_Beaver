import sys,random
sys.path.insert(0,'.')
from failin_lib import hubstep
def step(s,b):
    if s=='REJ': return s
    f,m,ph=s
    if ph=='P0':
        return (f,m,'P1') if b==1 else ('D',0,'P0')
    if ph=='P1':
        return (f,min(m+1,5),'P0') if b==0 else (f,m,'R2')
    if ph=='R2':
        if b==1: return (f,m,'R3')
        return 'REJ' if (f=='D' and m<5) else ('D',0,'P0')
    if ph=='R3':
        return (f,m,'R3') if b==1 else ('D',0,'P0')
START=('F',0,'P0')
def accepts(w):
    s=START
    for b in w+[0,0,0]: s=step(s,b)
    return s!='REJ'
def parse(W):
    i=0;x=0
    while W[i:i+2]=='10': i+=2;x+=1
    y=0
    while W[i:i+1]=='1': i+=1;y+=1
    return x,y,W[i+1:].rstrip('0')
def y2(l,x=40):
    W=hubstep('10'*(x-1)+'110'+l)
    if W is None: return None
    a,b,J=parse(W); return a+1,b,J
def strip(l):
    j=0
    while l[j:j+1]=='1': j+=1
    return l[j+1:].rstrip('0') if j<len(l) else ''
def rand_good():
    lv=[]
    lv.append((random.randint(0,8),random.choice([0,2,3,4,5,7])))
    for _ in range(random.randint(0,5)):
        j=random.choice([0,2,2,3,4,5,8])
        m=random.randint(5,9) if j==2 else random.randint(0,8)
        lv.append((m,j))
    return '0'.join('10'*m+'1'*j for m,j in lv).rstrip('0')
if __name__=="__main__":
  pass
else:
  raise SystemExit
random.seed(int(sys.argv[1])); bad=0; n=0
for t in range(int(sys.argv[2])):
    l=rand_good()
    if not accepts([int(c) for c in l]): continue
    for op in range(6):
        if random.random()<0.5:
            l2=strip(l)
        else:
            r=y2(l)
            if r is None: print("HALT/NORET",l); bad+=1; break
            l2=r[2]
        n+=1
        if not accepts([int(c) for c in l2]):
            bad+=1
            if bad<10: print("NOT CLOSED",l,"->",l2)
            break
        l=l2
print("ops",n,"bad",bad)
