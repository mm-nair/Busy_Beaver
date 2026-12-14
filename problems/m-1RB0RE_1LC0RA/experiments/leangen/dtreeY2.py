import sys
sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
g.LEFT[0]='l'
def segs_for(a,b,w):
    s=[]
    s.append(("lit",(w[::-1] if w else "")+"0"))
    if b=="sym": s.append(("blk","1","(b + 7)")); s.append(("lit",""))
    else: s[-1]=("lit",s[-1][1]+"1"*b)
    if a=="sym":
        s.append(("blk","01","(a + 8)"))
        s.append(("lit","011"))
    else:
        s[-1]=("lit",s[-1][1]+"01"*a+"011")
    s=[x for x in s if not (x[0]=="lit" and x[1]=="")] if False else s
    out=[]
    for x in s:
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        else: out.append(x)
    if out[-1][0]=="blk": out.append(("lit","011"))
    out.append(("blk","01","(x + 8)")); out.append(("lit","0"))
    fixed=[]
    for i,x in enumerate(out):
        if x[0]=="lit" and x[1]=="" : continue
        fixed.append(x)
    return fixed
def attempt(a,b,w):
    segs=segs_for(a,b,w)
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=200000,allow_peel=True); return ("ok",g.render(ev[-1][1],ev[-1][2]))
    except g.ChainFail as e: return ("chainfail",str(e))
    except RuntimeError as e: return ("err",str(e))
def explore(a,b,w,depth,out):
    r=attempt(a,b,w)
    if r[0]=="err" and "symbolic left" in r[1]:
        if depth==0: out.append((a,b,w,"DEEP")); return
        for c in "01": explore(a,b,w+c,depth-1,out)
        return
    out.append((a,b,w,r))
D=int(sys.argv[1])
stats={}
for a in list(range(8))+["sym"]:
    for b in [0]+list(range(2,7))+["sym"]:
        out=[]
        explore(a,b,"",D,out)
        deep=[o for o in out if o[3]=="DEEP"]; bad=[o for o in out if o[3]!="DEEP" and o[3][0]!="ok"]
        print("a",a,"b",b,"leaves",len(out),"deep",len(deep),"bad",len(bad), (" e.g. "+str(bad[0][3])[:80]) if bad else "", ("deep w: "+",".join(o[2] for o in deep[:6])) if deep else "")
