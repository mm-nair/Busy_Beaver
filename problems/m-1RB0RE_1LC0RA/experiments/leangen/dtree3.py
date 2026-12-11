import sys
sys.path.insert(0,'.')
import gen431 as g
from dtree431 import stop
K0=int(sys.argv[1]); DEPTH=int(sys.argv[2])
def attempt(y,kc,w):
    segs=[("lit",(w[::-1] if w else "0"))]
    if kc=="sym": segs.append(("blk","10","(k + %d)"%K0))
    elif kc>0: segs[0]=("lit",segs[0][1]+"10"*kc)
    if y: segs.append(("lit","1"*y))
    segs+=[("blk","01","(x + 9)"),("lit","0")]
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=60000,allow_peel=True); return ("ok",ev[-1][1])
    except g.ChainFail as e: return ("chainfail",str(e))
    except RuntimeError as e: return ("err",str(e))
def explore(y,kc,w,depth,out):
    if w.startswith("01"): return
    r=attempt(y,kc,w)
    if r[0]=="err" and "symbolic left" in r[1]:
        if depth==0: out.append((y,kc,w,"DEEP")); return
        for b in "01": explore(y,kc,w+b,depth-1,out)
        return
    out.append((y,kc,w,r))
stats={}
for y in (1,2):
    for kc in (["sym"] if len(sys.argv)>3 else list(range(K0))+["sym"]):
        out=[]
        explore(y,kc,"",DEPTH,out)
        for (yy,k,w,r) in out:
            tag=r if r=="DEEP" else r[0]
            stats[tag]=stats.get(tag,0)+1
            if tag!="ok": print("y",yy,"k",k,"w",w,tag, "" if r=="DEEP" else r[1][:80])
print(stats)
