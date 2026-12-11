import sys; sys.path.insert(0,'.')
import gen431b as g
g.LEFT[0]='l'; g.RIGHT[0]='r'
SEP="1010100"
SN="ABCDEF"
CARRY={'Cg':('C',''),'D':('D','0101'),'B':('B','0110')}
def run(c,n):
    st,ctx=CARRY[c]
    segs=[("lit",ctx+SEP+("10"*n if isinstance(n,int) else ""))]
    if not isinstance(n,int): segs+= [("blk","10",n),("lit","")]
    segs=[x for x in segs if not (x[0]=="lit" and x[1]=="")]
    if segs[-1][0]=="blk": segs.append(("lit",""))
    t=g.Tape(segs,0,len(ctx),SN.index(st))
    if segs[-1]==("lit",""):
        g.WATCH[0]=lambda t: t.si==len(t.segs)-1 and t.off==0 and len(t.segs[-1][1])==0
    else:
        g.WATCH[0]=lambda t: t.si==len(t.segs)-1 and t.off==len(t.segs[-1][1])
    ev,used=g.run(t,lambda t,k:False,max_steps=50000,allow_peel=True)
    return segs,ev,used
if __name__=="__main__":
    for c in CARRY:
        for n in (3,4,"(k + 5)"):
            try:
                segs,ev,used=run(c,n)
                print(c,n,"START",g.render(ev[0][1],ev[0][2]))
                print("    END ",g.render(ev[-1][1],ev[-1][2]))
            except Exception as e: print(c,n,"FAIL",e)
