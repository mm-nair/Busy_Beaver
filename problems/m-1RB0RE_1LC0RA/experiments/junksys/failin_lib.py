import random,sys
TM="1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"
T={}
for i,g in enumerate(TM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def hubstep(W):
    tape={i:int(c) for i,c in enumerate('010'+W)}
    pos=0;st=0;lo=0;n=0;hi=len(W)+3
    while n<10**7:
        b=tape.get(pos,0);tr=T[(st,b)]
        if tr is None: return None
        w,d,ns=tr;tape[pos]=w;pos+=d;st=ns;n+=1;hi=max(hi,pos)
        if pos<lo:
            lo=pos
            if st==0 and tape.get(pos+1,0)==1 and tape.get(pos+2,0)==0:
                r=max(k for k,v in tape.items() if v) 
                return ''.join(str(tape.get(i,0)) for i in range(pos+3,r+1))
def split(W):
    i=0;x=0
    while W[i:i+2]=='10': i+=2;x+=1
    y=0
    while W[i:i+1]=='1': i+=1;y+=1
    return x,y,W[i:]
