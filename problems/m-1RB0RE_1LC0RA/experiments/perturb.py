import sys,random,re
M='1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
T={}
for i,g in enumerate(M.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def run(tape,pos,st,N):
    for n in range(N):
        a=tape.get(pos,0); tr=T[(st,a)]
        if tr is None: return n
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns
    return None
random.seed(int(sys.argv[1]))
tape={}; pos=0; st=0
snaps=[]
for n in range(int(sys.argv[2])):
    a=tape.get(pos,0); w,d,ns=T[(st,a)]; tape[pos]=w; pos+=d; st=ns
    if n%997==0: snaps.append((dict(tape),pos,st))
halts=0; tries=0
for (tp,p,s) in random.sample(snaps,min(len(snaps),int(sys.argv[3]))):
    lo=min(tp); hi=max(tp)
    left="".join(str(tp.get(i,0)) for i in range(lo,p)); right="".join(str(tp.get(i,0)) for i in range(p+1,hi+1))
    for side in ("L","R"):
        s_=left if side=="L" else right
        runs=[(m.start(),m.end()) for m in re.finditer(r"(10){3,}|(01){3,}|1{3,}",s_)]
        for (a,b) in runs:
            seg=s_[a:b]; unit="1" if set(seg)=={"1"} else seg[:2]
            for delta in (-3,-2,-1,1,2,3):
                cnt=len(seg)//len(unit)+delta
                if cnt<1: continue
                ns_=s_[:a]+unit*cnt+s_[b:]
                L2,R2=(ns_,right) if side=="L" else (left,ns_)
                t2={}; 
                for i,c in enumerate(L2): t2[i]=int(c)
                hp=len(L2); t2[hp]=tp.get(p,0)
                for i,c in enumerate(R2): t2[hp+1+i]=int(c)
                tries+=1
                r=run(t2,hp,s,int(sys.argv[4]))
                if r is not None:
                    halts+=1
                    if halts<=5: print("HALT after",r,"side",side,"unit",unit,"delta",delta,"state","ABCDEF"[s],"left",left[-40:],"right",right[:40])
print("tries",tries,"halts",halts)
