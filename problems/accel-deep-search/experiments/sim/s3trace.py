import sys
from collections import Counter, deque
sys.setrecursionlimit(100000)
def nxt(s):
    t,a,b,L,r,R=s
    if t=="C":
        if a==0:
            if b==0: return None,"HALT"
            bb=b-1
            if bb%2==0:
                if not L: return ("F",bb+3,0,L,r,R),"C0odd-Lempty"
                c=L.pop(); return ("F",bb+3,c+1,L,r,R),"C0odd-pop"
            else:
                R.append(r+1)
                if not L: return ("C",2*(bb//2),0,L,0,R),"C0even-Lempty"
                c=L.pop(); return ("C",2*(bb//2),c+1,L,0,R),"C0even-pop"
        R.append(r); return ("F",a-1,b,L,0,R),"Cdec"
    ap=a+2*(r//2)
    if r%2==0:
        if not R: return ("C",ap+2,b,L,0,R),"Fe-Rempty"
        if R[-1]==0:
            if len(R)==1: R.pop(); return ("F",0,b+1,L,ap,R),"Fe-R0"
            R.pop(); e=R.pop()
            if ap%2==0: return ("F",ap+3,b+1,L,e,R),"Fe-00even"
            R.append(e+1); return ("C",2*(ap//2),b+1,L,0,R),"Fe-00odd"
        R[-1]-=1; return ("F",0,b+1,L,ap,R),"Fe-dec"
    if not R: R.append(0); return ("C",ap,b,L,0,R),"Fo-Rempty"
    e=R.pop(); L.append(b); return ("F",0,ap+1,L,e,R),"Fo-push"
s=("F",1,0,[],0,[])
N=int(sys.argv[1]); hist=deque(maxlen=6); shown=0
ev=Counter()
for n in range(N):
    s2,rule=nxt(s)
    if s2 is None: print("HALT"); break
    hist.append((rule, s2[0],s2[1],s2[2],len(s2[3]),s2[4],len(s2[5]), s2[5][-1] if s2[5] else None))
    if not s2[3]:
        ev[(rule,s2[0],s2[1]%2 if s2[1]>1 else s2[1],s2[2]%2)]+=1
    s=s2
for k,v in sorted(ev.items(),key=lambda kv:-kv[1])[:40]: print(v,k)
