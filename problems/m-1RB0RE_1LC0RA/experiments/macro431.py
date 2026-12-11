import sys
from fractions import Fraction as F
sys.path.insert(0,'.')
from reset431 import step_to_next_cycle
from rle import comp
cache={}
def rule(r,J):
    key=(r,J)
    if key in cache: return cache[key]
    res=[]
    for base in (60+r,90+r,120+r):
        out=step_to_next_cycle(base,J,maxsteps=5*10**7)
        res.append((base,out))
    if any(o[0]!="CYCLE" for _,o in res):
        cache[key]=("SPECIAL",[(b,o[0]) for b,o in res]); return cache[key]
    (b1,o1),(b2,o2),(b3,o3)=res
    if not (o1[2]==o2[2]==o3[2]): cache[key]=("JDEP",None); return cache[key]
    sl=F(o2[1]-o1[1],b2-b1); sl2=F(o3[1]-o2[1],b3-b2)
    if sl!=sl2: cache[key]=("NONAFF",None); return cache[key]
    c=o1[1]-sl*b1
    cache[key]=("AFF",(sl,c,o1[2]))
    return cache[key]
Y=int(sys.argv[1]); J=sys.argv[2] if len(sys.argv)>2 and sys.argv[2]!="-" else ""
N=int(sys.argv[3]) if len(sys.argv)>3 else 50
for i in range(N):
    kind,data=rule(Y%3,J)
    if kind!="AFF":
        print("STOP at cycle",i,"Y",Y,"J",comp(J) if J else "-",kind,data); break
    sl,c,J2=data
    Yn=sl*Y+c
    assert Yn==int(Yn)
    print(i,"Y",Y,"mod3",Y%3,"J",comp(J) if J else "-","->",int(Yn),comp(J2) if J2 else "-")
    Y=int(Yn); J=J2
