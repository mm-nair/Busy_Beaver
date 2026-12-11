import sys
sys.path.insert(0,'.')
from rle import comp
MM='1LB0LE_1RC0LA_0RD1RB_1RA1RE_0RB0RF_1RD---'
T={}
for i,g in enumerate(MM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def rp(units,pre="0101010",sentinel=30):
    s=[1,1,1,1]+[int(c) for c in pre]
    start=len(s)
    for a in units: s+= [0,1]*a+[0]
    endpos=len(s)
    s+=[0,1]*sentinel
    tape=dict(enumerate(s)); pos=4; st=1
    for n in range(10**6):
        tr=T[(st,tape.get(pos,0))]
        if tr is None: return "HALT"
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns
        if pos<0: return "LEFT"
        if pos>=endpos+8: break
    return "".join(str(tape.get(p,0)) for p in range(4,endpos)), "ABCDEF"[st]
for units in [[10],[10,10],[8,10],[7,10],[6,10],[5,10],[4,10],[3,10],[2,10],[1,10],[10,3,10],[10,2,2,10]]:
    r=rp(units)
    print(units, r if isinstance(r,str) else (comp(r[0]),r[1]))
