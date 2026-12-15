from explore import step_from
import random
def hubP(fam,a):
    if fam==1: return [3*a+3]
    if fam==2: return [3*a+6,3]
    if fam==3: return [3]+[2]*a+[5,3]
    if fam==4: return [3]+[2]*a+[8]
def classify(runs):
    X=runs[-1]
    if X<35 or X%3!=2: return None
    body=runs[:-1]
    m=0
    while m<len(body) and body[len(body)-1-m]==2: m+=1
    P=body[:len(body)-m]
    t=(X-35)//3
    if len(P)==1 and P[0]%3==0 and P[0]>=3: return (1,P[0]//3-1,m,t)
    if len(P)==2 and P[1]==3 and P[0]%3==0 and P[0]>=6: return (2,P[0]//3-2,m,t)
    if len(P)>=3 and P[0]==3 and P[-2:]==[5,3] and all(x==2 for x in P[1:-2]) and len(P)-3>=1: return (3,len(P)-3,m,t)
    if len(P)>=2 and P[0]==3 and P[-1]==8 and all(x==2 for x in P[1:-1]) and len(P)-2>=1: return (4,len(P)-2,m,t)
    return ('?',tuple(P),m,t)
def next_hub(fam,a,m,t):
    runs=hubP(fam,a)+[2]*m+[3*t+35]
    kind='R'; cur=runs
    for it in range(40):
        r=step_from(kind,cur,maxsteps=50_000_000)
        if r[0] in ('HALT','TIMEOUT'): return r[0]
        (kind,cur),n=r; cur=list(cur)
        if kind=='R':
            h=classify(cur)
            if h: return h
    return 'NOHUB'
random.seed(3)
res={}
for fam in (1,2,3,4):
    for mcase in (0,1,2,3):
        for trial in range(3):
            a=random.randint(0,4) if fam<=2 else random.randint(1,4)
            t=random.randint(0,12); m=mcase if mcase<2 else mcase+2*random.randint(0,3)
            h=next_hub(fam,a,m,t)
            print(fam,(a,m,t),'->',h,flush=True)
