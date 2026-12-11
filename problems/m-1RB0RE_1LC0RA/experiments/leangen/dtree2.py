import sys
sys.path.insert(0,'.')
import gen431 as g
from dtree431 import stop
def attempt(y,w):
    segs=[("lit",(w[::-1] if w else "0")),("blk","10","k"),("lit","1"*y if y else ""),("blk","01","(x + 9)"),("lit","0")]
    segs=[s for s in segs if not (s[0]=="lit" and s[1]=="")]
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=50000,allow_peel=True); return ("ok",ev[-1][1])
    except g.ChainFail as e: return ("chainfail",str(e))
    except RuntimeError as e: return ("err",str(e))
def explore(y,w,depth,out):
    r=attempt(y,w)
    if r[0]=="err" and "symbolic left" in r[1]:
        if depth==0: out.append((y,w,"DEEP")); return
        for b in "01": explore(y,w+b,depth-1,out)
        return
    out.append((y,w,r))
for y in (1,2):
    out=[]
    for w0 in ("0","11","10"):
        explore(y,w0,6,out)
    for (yy,w,r) in out:
        print("y",yy,"l = (01)^k 0? .. w",w, r if r=="DEEP" else (r[0], r[1] if r[0]=="ok" else r[1][:70]))
