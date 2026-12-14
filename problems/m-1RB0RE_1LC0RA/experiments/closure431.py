import sys
sys.path.insert(0,'.')
from fractions import Fraction as F
from reset431 import step_to_next_cycle
from rle import comp
def rule(r,J):
    res=[]
    for base in (60+r,90+r,120+r,150+r):
        res.append((base,step_to_next_cycle(base,J,maxsteps=10**8)))
    if any(o[0]!="CYCLE" for _,o in res): return ("SPECIAL",[(b,o[0],o[1]) for b,o in res])
    if len(set(o[2] for _,o in res))!=1: return ("JDEP",[(b,o[1],comp(o[2])) for b,o in res])
    sls=set(F(res[i+1][1][1]-res[i][1][1],res[i+1][0]-res[i][0]) for i in range(3))
    if len(sls)!=1: return ("NONAFF",None)
    sl=sls.pop(); c=res[0][1][1]-sl*res[0][0]
    return ("AFF",(sl,c,res[0][1][2]))
if __name__!="__main__": pass
seen={"":None}; todo=[""]; lim=int(sys.argv[1]) if __name__=="__main__" else 0
while todo and len(seen)<lim:
    J=todo.pop(0)
    for r in range(3):
        k,d=rule(r,J)
        if k!="AFF":
            print("!!",comp(J) if J else "-","r",r,k,d); continue
        sl,c,J2=d
        print(comp(J) if J else "-","r",r,"-> Y'=",sl,"Y +",c,"J'=",comp(J2) if J2 else "-")
        if J2 not in seen:
            seen[J2]=None; todo.append(J2)
print("states",len(seen),"open",len(todo))
