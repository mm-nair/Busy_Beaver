import sys; sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
SEP="1010100"; SN="ABCDEF"
CARRY={'Cg':('C',''),'D':('D','0101'),'B':('B','0110')}
def run(c,nl,n0,xoff=20):
    g.LEFT[0]='l'; g.RIGHT[0]='default'; g.WATCH[0]=None
    st,ctx=CARRY[c]
    segs=[("lit",ctx+SEP+("10"*nl if isinstance(nl,int) else ""))]
    if not isinstance(nl,int): segs+=[("blk","10",nl),("lit","")]
    segs+=[("lit",SEP+"10"*n0+SEP),("blk","10","(x + %d)"%xoff),("lit","1")]
    out=[]
    for x in segs:
        if x[0]=="lit" and x[1]=="": continue
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        else: out.append(x)
    t=g.Tape(out,0,len(ctx),SN.index(st))
    ev,used=g.run(t,stop,max_steps=100000,allow_peel=True)
    return out,ev,used
if __name__=="__main__":
    for c in CARRY:
        for nl in (3,4,"(k + 5)"):
            for n0 in (0,1,2):
                try:
                    segs,ev,used=run(c,nl,n0)
                    print(c,nl,n0,"OK",g.render(ev[-1][1],ev[-1][2])[-160:])
                except Exception as ex: print(c,nl,n0,"FAIL",str(ex)[:70])
