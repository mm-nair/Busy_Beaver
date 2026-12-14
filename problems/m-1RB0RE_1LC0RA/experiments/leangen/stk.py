import sys,re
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
def build(front,deep,X,xoff=30):
    s=[("lit","0")]
    Xm,Xj=X
    s+= [("blk","1",Xj),("lit","01"),("blk","01",Xm)] if Xj else [("lit","01"),("blk","01",Xm)]
    for (mexpr) in reversed(deep): s+=[("lit","011"),("blk","01",mexpr)]
    fm,fj=front
    s+=[("lit","0"+"1"*fj)]+([("blk","01",fm)] if fm else [])
    s+=[("lit","011"),("blk","01","(x + %d)"%xoff),("lit","0")]
    return norm(s)
def go(front,deep,X,show=True):
    segs=build(front,deep,X)
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=400000,allow_peel=True)
    except Exception as e:
        print("FAIL",str(e)[:120]); return None
    if show:
        for e in ev:
            if e[0] in ("chainL","chainR","carryR"): print(" ",e[0],e[3],"seg",e[1][1],e[1][3])
        print(g.render(ev[-1][1],ev[-1][2]))
    return ev
if __name__=="__main__":
    go(("(m0 + 8)",2),["(m1 + 5)","(m2 + 5)"],("(m4 + 0)","(j4 + 3)"))
