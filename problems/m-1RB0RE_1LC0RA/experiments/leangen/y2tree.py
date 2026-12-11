import sys,re
sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
g.LEFT[0]='l'
M0=int(sys.argv[1]) if len(sys.argv)>1 else 1
J0=int(sys.argv[2]) if len(sys.argv)>2 else 3
MAXOFF=12
def norm(segs):
    out=[]
    for x in segs:
        if x[0]=="lit" and x[1]=="": continue
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        elif x[0]=="blk" and out and out[-1][0]=="blk":
            v=x[2]; m=re.fullmatch(r"\((\w+) \+ (\d+)\)",v)
            out.append(("lit",x[1])); out.append(("blk",x[1],"(%s + %d)"%(m.group(1),int(m.group(2))-1)))
        else: out.append(x)
    return out
def piece(spec,var,word):
    if spec[0]=="lit": return [("lit",word*spec[1])]
    return [("blk",word,"(%s + %d)"%(var,spec[1]))]
def build(levels):
    s=[]
    for i in reversed(range(len(levels))):
        m,j=levels[i]
        s+=[("lit","0")]+piece(j,"j%d"%i,"1")+piece(m,"m%d"%i,"01")
    s+=[("lit","011"),("blk","01","(x + 8)"),("lit","0")]
    return norm(s)
def attempt(levels):
    segs=build(levels)
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=400000,allow_peel=True); return ("ok",ev,used,segs)
    except g.ChainFail as e: return ("chain",str(e))
    except RuntimeError as e: return ("err",str(e))
def splits(spec,isj):
    if spec[0]=="lit": return None
    K=spec[1]
    if K>=MAXOFF: return None
    vals=[("lit",v) for v in range(K,K+2) if not (isj and v==1)]
    return vals+[("sym",K+2)]
leaves=[]; fails=[]
def explore(levels,depth):
    r=attempt(levels)
    if r[0]=="ok": leaves.append((levels,r)); return
    if r[0]=="err" and "symbolic left" in r[1]:
        if depth==0: fails.append((levels,"DEEP")); return
        for m in [("lit",v) for v in range(M0)]+[("sym",M0)]:
            for j in [("lit",0)]+[("lit",v) for v in range(2,J0)]+[("sym",J0)]:
                explore(levels+[(m,j)],depth-1)
        return
    if r[0]=="chain":
        for i in range(len(levels)):
            for k in (0,1):
                sp=splits(levels[i][k],k==1)
                if sp:
                    for v in sp:
                        nl=list(levels); nl[i]=(v,levels[i][1]) if k==0 else (levels[i][0],v)
                        explore(nl,depth)
                    return
        fails.append((levels,r[1][:60])); return
    fails.append((levels,r[1][:60]))
D=int(sys.argv[3]) if len(sys.argv)>3 else 3
explore([],D)
print("leaves",len(leaves),"fails",len(fails))
for f in fails[:20]: print("FAIL",f)
import pickle; pickle.dump([l for l,_ in leaves],open('y2leaves.pkl','wb'))
