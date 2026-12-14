import sys
sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
g.LEFT[0]='l'
def norm(segs):
    out=[]
    for x in segs:
        if x[0]=="lit" and x[1]=="": continue
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        else: out.append(x)
    return out
def build(a,c,d,pre="0"):
    s=[("lit",pre)]
    s+= [("blk","1","(d + 7)"),("lit","")] if d=="sym" else [("lit","1"*d)]
    s+=[("lit","1")]
    s+= [("blk","01","(c + 6)"),("lit","")] if c=="sym" else [("lit","01"*c)]
    s+=[("lit","0011")]
    s+= [("blk","01","(a + 8)"),("lit","")] if a=="sym" else [("lit","01"*a)]
    s+=[("lit","011"),("blk","01","(x + 8)"),("lit","0")]
    return norm(s)
def attempt(a,c,d,pre="0"):
    segs=build(a,c,d,pre)
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=400000,allow_peel=True); return ("ok",g.render(ev[-1][1],ev[-1][2]))
    except g.ChainFail as e: return ("chainfail",str(e)[:80])
    except RuntimeError as e: return ("err",str(e)[:80])
if __name__=="__main__":
    for a in ["sym",0,1,3]:
        for c in ["sym",0,1,2,3,4,5,6]:
            for d in ["sym",0,2,3,4,5,6]:
                r=attempt(a,c,d)
                print(a,c,d,r[0],r[1][:60] if r[0]!="ok" else "")
