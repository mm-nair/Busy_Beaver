import sys; sys.path.insert(0,'.')
import gen431b as g
g.LEFT[0]='l'; g.RIGHT[0]='r'
SEP="1010100"
def P(spec,var,word):
    if isinstance(spec,int): return [("lit",word*spec)]
    return [("blk",word,spec),("lit","")]
def norm(segs):
    out=[]
    for x in segs:
        if x[0]=="lit" and x[1]=="": 
            out.append(x); continue
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        else: out.append(x)
    res=[]
    for i,x in enumerate(out):
        if x[0]=="lit" and x[1]=="" and not (i==len(out)-1): continue
        res.append(x)
    return res
def run(mX,jX,nd):
    left=[("lit","0")]+P(jX,"j","1")+(P(mX,"m","01") if not (isinstance(mX,int) and mX==0) else [])
    left=[x for x in left if not (x[0]=="lit" and x[1]=="")]
    if left[-1][0]=="blk": left[-1:]=[("lit","01"),("blk","01",left[-1][2].replace("+ 1)","+ 0)") if False else left[-1][2])]
    segs=left+[("lit","")]
    segs=[x for x in segs if not (x[0]=="lit" and x[1]=="")]
    if segs[-1][0]=="blk":
        v=segs[-1][2]
        import re
        mm=re.fullmatch(r"\((\w+) \+ (\d+)\)",v)
        segs[-1]=("blk","01","(%s + %d)"%(mm.group(1),int(mm.group(2))-1)); segs.append(("lit","01"))
    headseg=len(segs)-1; headoff=len(segs[-1][1])-1
    segs[-1]=("lit",segs[-1][1]+SEP+("10"*nd if isinstance(nd,int) else ""))
    if not isinstance(nd,int): segs+=[("blk","10",nd),("lit","")]
    else: segs.append(("lit",""))
    t=g.Tape(segs,headseg,headoff,1)
    g.WATCH[0]=lambda t: t.si==len(t.segs)-1 and t.off==0 and len(t.segs[-1][1])==0
    ev,used=g.run(t,lambda t,k:False,max_steps=100000,allow_peel=True)
    return segs,ev,used
if __name__=="__main__":
    for mX in (0,1,"(m + 2)"):
        for jX in (0,3,4,5,"(j + 6)"):
            for nd in (3,4,"(k + 5)"):
                try:
                    segs,ev,used=run(mX,jX,nd)
                    e=ev[-1][1]
                    print(mX,jX,nd,"OK state",e[3],g.render(e,ev[-1][2])[:150])
                except Exception as ex: print(mX,jX,nd,"FAIL",str(ex)[:80])
