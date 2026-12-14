import sys; sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
SEP="1010100"; SN="ABCDEF"
W={0:"100",1:"10100",2:SEP,3:"10"+SEP,4:"1010"+SEP}
CARRY={'cg':('C',''),'cd':('D','0101'),'cb':('B','0110'),'ca':('A','011')}
def run(c,m0,extra="",xoff=20):
    g.LEFT[0]='l'; g.RIGHT[0]='default'; g.WATCH[0]=None; g.STOPLEFT[0]=False
    st,ctx=CARRY[c]; ctx=extra+ctx
    segs=[("lit",ctx+SEP+W[m0]),("blk","10","(x + %d)"%xoff),("lit","1")]
    t=g.Tape(segs,0,len(ctx),SN.index(st))
    return g.run(t,stop,max_steps=100000,allow_peel=True)
if __name__=="__main__":
    for c in CARRY:
        for m0 in range(5):
            try:
                ev,used=run(c,m0); print(c,m0,"OK",g.render(ev[-1][1],ev[-1][2])[-90:])
            except Exception as e: print(c,m0,"FAIL",str(e)[:60])
