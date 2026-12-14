import sys,random
TM="1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"
T={}
for i,g in enumerate(TM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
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
def mk(lv): return '0'.join('10'*m+'1'*j for m,j in lv)
def hub(l,x):
    W='10'*(x-1)+'110'+l
    tape={i:int(c) for i,c in enumerate('010'+W)}
    pos=0;st=0;lo=0
    for n in range(10**7):
        b=tape.get(pos,0);tr=T[(st,b)]
        if tr is None: return 'HALT'
        w,d,ns=tr;tape[pos]=w;pos+=d;st=ns
        if pos<lo:
            lo=pos
            if st==0 and tape.get(pos+1,0)==1 and tape.get(pos+2,0)==0:
                r=max(k for k,v in tape.items() if v)
                s=''.join(str(tape.get(i,0)) for i in range(pos+3,r+1))
                i=0;xx=0
                while s[i:i+2]=='10': i+=2;xx+=1
                y=0
                while s[i:i+1]=='1': i+=1;y+=1
                return xx+1,y,levels(s[i+1:].rstrip('0')),n
    return 'NORET'
if __name__=="__main__":
    random.seed(1)
    for t in range(25):
        k=random.randint(1,4)
        lv=[(random.randint(0,12),2) for _ in range(k)]+[(random.randint(0,12),random.choice([0,3,4,5,8]))]
        print(lv,'->',hub(mk(lv),60))
