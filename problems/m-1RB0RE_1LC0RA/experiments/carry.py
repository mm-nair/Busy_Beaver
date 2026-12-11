import sys,random,collections
MM='1LB0LE_1RC0LA_0RD1RB_1RA1RE_0RB0RF_1RD---'
T={}
for i,g in enumerate(MM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
random.seed(int(sys.argv[1])); W=int(sys.argv[2])
sits=collections.Counter()
trans=collections.defaultdict(set)
for trial in range(int(sys.argv[3])):
    units=[random.choice([1,2,3,4,5,6,7,8,9,10,12,15]) for _ in range(random.randint(2,8))]
    s=[1,1,1,1]+[0,1,0,1,0,1,0]
    starts=[]
    for a in units:
        starts.append(len(s)); s+=[0,1]*a+[0]
    endpos=len(s); s+=[0,1]*40
    tape=dict(enumerate(s)); pos=4; st=1
    seen=set(); order=[]
    for n in range(10**6):
        for ui,p in enumerate(starts):
            if pos==p and ui not in seen:
                seen.add(ui)
                win="".join(str(tape.get(q,0)) for q in range(p-W,p))
                order.append((ui,("ABCDEF"[st],win)))
        tr=T[(st,tape.get(pos,0))]
        if tr is None: print("HALT"); break
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns
        if pos<0 or pos>=endpos+10: break
    for i,(ui,sit) in enumerate(order):
        sits[sit]+=1
        if i+1<len(order) and order[i+1][0]==ui+1:
            trans[(sit,units[ui])].add(order[i+1][1])
print("distinct situations at unit starts:",len(sits))
for s,c in sits.most_common(30): print(c,s)
amb=[(k,v) for k,v in trans.items() if len(v)>1]
print("transitions",len(trans),"ambiguous",len(amb))
for k,v in amb[:5]: print(k,v)
