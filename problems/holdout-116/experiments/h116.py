import sys
sys.setrecursionlimit(100000)
def evalR(a,b,c,d1):
    if b==0: return ("C0",0,2*a+7) if not d1 else ("C0",0,2*(a+c)+5)
    if b==1:
        if not d1: return ("C0",0,2*a+5)
        if c==0: return None
        return ("C1",0,2*a+5,c)
    if b==2:
        if not d1: return None
        return ("C0",a+c+3,0)
    return ("C0",a+3,b-3) if not d1 else ("C1",a+3,b-3,c)
def evalS(a,b,c,d1):
    if b==0: return ("C0",a+2,0) if not d1 else ("C0",0,2*(a+c)+4)
    if b==1:
        if not d1: return ("C0",0,2*a+4)
        if c==0: return evalR(a+1,0,0,False)
        return ("C1",0,2*a+4,c)
    return evalR(a+1,b-2,c,d1)
def evalM(k,u,b,c,d1):
    while True:
        if k==0: return evalS(u+2,b,c,d1)
        kp=k-1
        if b==0:
            if not d1:
                if k==1: return ("C1",0,0,u+5)
                if k==2: return ("C1",0,3,u+5)
                if k==3: return ("C1",0,4,u+5)
                if k==4: return ("C1",2,2,u+5)
                if k==5: return evalS(0,5,u+5,True)
                k,u,b,c,d1=k-6,0,3,u+5,True; continue
            else:
                if kp==0: return ("C0",2,2*(u+c)+6)
                if kp==1: return evalS(0,2*(u+c)+9,0,False)
                k,u,b,c,d1=kp-2,0,2*(u+c)+7,0,False; continue
        if b==1:
            if not d1:
                if kp==0: return ("C0",2,2*u+6)
                if kp==1: return evalS(0,2*u+9,0,False)
                k,u,b,c,d1=kp-2,0,2*u+7,0,False; continue
            if c==0:
                k,u,b,c,d1=kp,u+2,0,0,False; continue
            if kp==0: return ("C1",2,2*u+6,c)
            if kp==1: return evalS(0,2*u+9,c,True)
            k,u,b,c,d1=kp-2,0,2*u+7,c,True; continue
        # b>=2: bulk: M(k,u,b) -> M(k-1,u+2,b-2) repeatedly
        t=min(k, b//2)
        if t>=1 and t<k and b-2*t>=0 and t==b//2:
            k,u,b=k-t,u+2*t,b-2*t; continue
        if t>=1 and t==k:
            k,u,b=0,u+2*t,b-2*t; continue
        k,u,b=kp,u+2,b-2
def evalW(k,b,c,d1):
    if k==0: return ("C1",2,b,c) if d1 else ("C0",2,b)
    if k==1: return evalS(0,b+3,c,d1)
    return evalM(k-2,0,b+1,c,d1)
def evalCPos(a,b,c,d1):
    if b==0:
        if d1 and c==0:
            return evalS(0,2,0,False) if a==1 else evalM(a-2,0,0,0,False)
        return evalS(0,1,c,d1) if a==1 else evalW(a-2,2,c,d1)
    return evalS(0,b+1,c,d1) if a==1 else evalM(a-2,0,b-1,c,d1)
def nxt(s):
    if s[0]=="C0":
        _,a,b=s
        if a==0:
            if b==0: return evalCPos(2,1,0,False)
            if b==1: return None
            return evalCPos(2,b-2,0,False)
        return evalCPos(a,b,0,False)
    _,a,b,c=s
    if a==0:
        if b==0:
            if c==0: return None
            return evalCPos(2,1,c,True)
        if b==1: return ("C0",c+2,0)
        return evalCPos(2,b-2,c,True)
    return evalCPos(a,b,c,True)
if __name__=="__main__":
    s=("C0",0,3); N=int(sys.argv[1])
    for i in range(N):
        if i<int(sys.argv[2]): print(i,s)
        s=nxt(s)
        if s is None: print("HALT at",i); break
    print("final", i, s if s is None else (s[0],)+tuple(x.bit_length() for x in s[1:]))
