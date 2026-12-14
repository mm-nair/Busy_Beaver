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
def P(v,spec,word):
    if isinstance(spec,int): return [("lit",word*spec)]
    return [("blk",word,"(%s + %d)"%(v,spec[1])),("lit","")]
def Q(v,spec,word):
    if isinstance(spec,int): return [("lit",word*spec)]
    return [("lit",word),("blk",word,"(%s + %d)"%(v,spec[1]-1)),("lit","")]
def disp_head(a,b):
    return P("b",b,"1")+P("a",a,"01")
def build(case):
    kind=case[0]
    if kind=="H":
        _,a,b=case
        s=[("lit","0")]+P("b",b,"1")+Q("a",a,"01")
    elif kind=="SEG":
        _,a,c,d=case
        s=[("lit","0")]+P("d",d,"1")+[("lit","1")]+P("c",c,"01")+[("lit","0011")]+P("a",a,"01")
    elif kind=="ONES":
        _,a,k=case
        s=[("lit","0")]+P("k",k,"1")+[("lit","011")]+P("a",a,"01")
    elif kind=="ZZ":
        _,a=case
        s=[("lit","00011")]+P("a",a,"01")
    s+=[("lit","011"),("blk","01","(x + 8)"),("lit","0")]
    return norm(s)
def attempt(case):
    segs=build(case)
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=400000,allow_peel=True); return ("ok",ev,used,segs)
    except Exception as e: return ("fail",str(e)[:90])
