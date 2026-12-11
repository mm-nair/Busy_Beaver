import sys
sys.path.insert(0,'.')
from rle import comp
M='1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
T={}
for i,g in enumerate(M.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
Z=int(sys.argv[1]); J=sys.argv[2]
tape=dict(enumerate([0,1,0]+[1]*Z+[int(c) for c in J])); pos=0; st=0; lo=0; hi=max(tape)
lastpos=None
for n in range(10**7):
    a=tape.get(pos,0); w,d,ns=T[(st,a)]; tape[pos]=w; pos+=d; st=ns
    newrec=False
    if pos<lo: lo=pos; newrec=True
    if pos>hi: hi=pos; newrec=True
    turn = (lastpos is not None and d!=lastpos)
    lastpos=d
    s="".join(str(tape.get(p,0)) for p in range(lo,hi+1))
    if newrec or (turn and pos>Z-10):
        k=pos-lo
        print(n,"ABCDEF"[st],comp(s[:k]),"|"+s[k]+"|",comp(s[k+1:]).rstrip())
    if pos==lo and st==0 and tape.get(pos+1)==1 and tape.get(pos+2)==0 and tape.get(pos+3)==1 and tape.get(pos+4)==1 and n>10: break
