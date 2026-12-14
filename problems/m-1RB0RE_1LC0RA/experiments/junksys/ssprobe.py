import sys
sys.path.insert(0,'.')
from rle import comp
TM="1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"
T={}
for i,g in enumerate(TM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def run(W):
    tape={i:int(c) for i,c in enumerate('010'+W)}
    pos=0;st=0;lo=0;hi=0;minx=10**9
    for n in range(10**7):
        b=tape.get(pos,0);tr=T[(st,b)]
        if tr is None: return None
        w,d,ns=tr;tape[pos]=w;pos+=d;st=ns;hi=max(hi,pos)
        if pos<lo:
            lo=pos
            if st==0 and tape.get(pos+1,0)==1 and tape.get(pos+2,0)==0:
                r=max(k for k,v in tape.items() if v)
                return ''.join(str(tape.get(i,0)) for i in range(pos+3,r+1)), n
    return None
for m1 in (1,4,6):
  for m2 in (2,4,6,10,14):
    for tail in ('','0'+'10'*6+'1111'):
        x=40
        l='10'*m1+'110'+'10'*m2+'11'+tail
        r=run('10'*(x-1)+'110'+l)
        print(m1,m2,'tail' if tail else '-', comp(r[0]), 'steps',r[1])
