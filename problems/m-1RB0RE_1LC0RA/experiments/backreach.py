import sys,random,collections
MM='1LB0LE_1RC0LA_0RD1RB_1RA1RE_0RB0RF_1RD---'
T={}
for i,g in enumerate(MM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
random.seed(int(sys.argv[1]))
hist=collections.Counter(); worst=None
for trial in range(int(sys.argv[2])):
    units=[random.choice([1,2,3,4,5,6,7,8,9,10,12,15]) for _ in range(random.randint(2,8))]
    s=[1,1,1,1]+[0,1,0,1,0,1,0]
    starts=[]
    for a in units:
        starts.append(len(s)); s+=[0,1]*a+[0]
    endpos=len(s); s+=[0,1]*40
    tape=dict(enumerate(s)); pos=4; st=1; maxstart=-1
    back=0
    for n in range(10**6):
        for ui,p in enumerate(starts):
            if pos>=p and ui>maxstart: maxstart=ui
        if maxstart>=0:
            d=starts[maxstart]-pos
            if d>back: back=d
            if d>40 and worst is None: worst=(units,maxstart,"ABCDEF"[st])
        tr=T[(st,tape.get(pos,0))]
        w,dd,ns=tr; tape[pos]=w; pos+=dd; st=ns
        if pos<0 or pos>=endpos+10: break
    hist[min(back,99)]+=1
print(sorted(hist.items())); print("example of far back-reach:",worst)
