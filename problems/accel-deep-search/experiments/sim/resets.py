import sys,re
from tm import parse
def rle(s):
    out=[];i=0
    return s
def run(s,steps,side,maxprint):
    T=parse(s); tape=bytearray(1<<22); off=1<<21; pos=0; st=0; lo=0; hi=0; printed=0
    for n in range(steps):
        sym=tape[pos+off]
        tr=T[(st,sym)]
        if tr is None:
            print("HALT",n); return
        w,d,ns=tr; tape[pos+off]=w; pos+=d; st=ns
        if pos<lo:
            lo=pos
            if side=="L":
                t="".join(str(tape[p+off]) for p in range(lo,hi+1))
                print(n,"ABCDEF"[st],t); printed+=1
        if pos>hi:
            hi=pos
            if side=="R":
                t="".join(str(tape[p+off]) for p in range(lo,hi+1))
                print(n,"ABCDEF"[st],t); printed+=1
        if printed>=maxprint: return
run(sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
