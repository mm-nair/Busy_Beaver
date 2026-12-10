import sys,re
tm="1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"
T={}
for i,g in enumerate(tm.split("_")):
    for b in range(2):
        t=g[3*b:3*b+3]
        T[(i,b)]=None if t[2]=="-" else (int(t[0]),1 if t[1]=="R" else -1,ord(t[2])-65)
N=int(sys.argv[1]); a0=int(sys.argv[2]); a1=int(sys.argv[3]); md=int(sys.argv[4]); ph=int(sys.argv[5])
tape=bytearray(1<<23);pos=1<<22;st=0;hi=pos;nb=0;lo=pos
Pr=[1,11,3,1,3,1,1,5,3,7,3,7]
for k in range(N):
    b=tape[pos];v,d,ns=T[(st,b)];tape[pos]=v;pos+=d;st=ns
    if pos<lo: lo=pos
    if pos>hi:
        hi=pos;nb+=1
        if nb>a1: break
        if a0<=nb and nb%md==ph:
            s="".join(map(str,tape[lo:hi+1])).strip("0")
            r=[len(x) for x in s.split("0")]
            if r[:12]!=Pr: print(nb,"noP");continue
            i=12;n=0
            while r[i]==5: i+=1;n+=1
            j=len(r)
            k=0
            while j>=2 and r[j-2:j]==[1,3]: j-=2;k+=1
            mid=r[i:j]
            bits="0".join("1"*x for x in mid)
            print(nb,"n",n,"k",k,"len",len(bits),mid,bits)
