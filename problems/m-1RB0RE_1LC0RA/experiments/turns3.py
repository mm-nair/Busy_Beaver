import sys; sys.path.insert(0,'.')
from rle import comp
M='1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
T={}
for i,g in enumerate(M.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
x,y,J=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else ""
tape=dict(enumerate([0]+[1,0]*x+[1]*y+[int(c) for c in J]+[0,0,0])); pos=0; st=0; lo=0; hi=max(tape); last=None
for n in range(10**6):
    a=tape.get(pos,0); w,d,ns=T[(st,a)]; tape[pos]=w; pos+=d; st=ns
    if last is not None and last!=d and n>=0:
        s=''.join(str(tape.get(p,0)) for p in range(lo,hi+1)); k=pos-lo
        print(n,'ABCDEF'[st],comp(s[:k]) if k>0 else '','['+s[k]+']',comp(s[k+1:]))
    last=d; lo=min(lo,pos); hi=max(hi,pos)
    if n>5 and st==0 and pos==lo and tape.get(pos+1)==1 and tape.get(pos+2)==0: print('HUB',n); break
