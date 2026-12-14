import sys,re,collections
sys.path.insert(0,'.')
from fractions import Fraction as F
from reset431 import step_to_next_cycle
from rle import comp
cache={}
def rule(r,J):
    key=(r,J)
    if key in cache: return cache[key]
    res=[]
    for base in (60+r,90+r,120+r):
        out=step_to_next_cycle(base,J,maxsteps=5*10**7)
        if out[0]!="CYCLE": cache[key]=None; return None
        res.append((base,out))
    if len(set(o[2] for _,o in res))!=1: cache[key]=None; return None
    sl=F(res[1][1][1]-res[0][1][1],30); c=res[0][1][1]-sl*res[0][0]
    cache[key]=(sl,c,res[0][1][2]); return cache[key]
if __name__=="__main__":
    Y=52; J=""
    shapes=collections.Counter(); maxlen=0
    N=int(sys.argv[1])
    for i in range(N):
        d=rule(Y%3,J)
        if d is None: print("rule failure at cycle",i,"J",comp(J) if J else '-'); break
        sl,c,J2=d
        Y=int(sl*Y+c); J=J2
        sh=re.sub(r"\^\d+","^*",comp(J)) if J else "-"
        shapes[sh]+=1; maxlen=max(maxlen,len(J))
    print("cycles",i+1,"distinct junk words",len(cache),"max junk len",maxlen)
    for s,c in shapes.most_common(40): print(c,s)
