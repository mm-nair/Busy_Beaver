import sys; sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
SEP="1010100"; SN="ABCDEF"
W={0:"100",1:"10100",2:SEP,3:"10"+SEP,4:"1010"+SEP}
CARRY={'cg':('C',''),'cd':('D','0101'),'cb':('B','0110'),'ca':('A','011')}
def disp(lst): return ''.join(map(str,lst[::-1]))
U=[1,0]*4+[1,1,0,1,0,1,0]
F={'cg':[1,1,1],'cd':[0,1,0,1,0,1,0]}
def gen(name,segs,hs,ho,st,vs):
    g.LEFT[0]='l'; g.RIGHT[0]='default'; g.WATCH[0]=None; g.STOPLEFT[0]=False
    t=g.Tape(segs,hs,ho,SN.index(st))
    ev,used=g.run(t,stop,max_steps=200000,allow_peel=True)
    return g.macro_lemma(name,vs,ev),used,ev
if __name__=="__main__":
    out=["import M1RB0RE.StackRun","","namespace M1RB0RE","","open BusyBeaver SixState Turing",""]
    lems=[]; chains={}
    def add(lem,used):
        for cn,u in used.items():
            nn=cn+"_fn"; chains[nn]=u; lem=lem.replace(cn+" ",nn+" ")
        lems.append(lem)
    for c,(st,ctx) in CARRY.items():
        for m0 in range(5):
            if (c,m0) in (('cb',1),('cb',4),('ca',2)): continue
            segs=[("lit",ctx+SEP+W[m0]),("blk","10","(x + 20)"),("lit","1")]
            lem,used,ev=gen("final_raw_%s_%d"%(c,m0),segs,0,len(ctx),st,["x"])
            add(lem,used)
    for cp in ('cg','cd'):
        for m0 in (1,4):
            for u in (0,1,"(u + 2)"):
                left=disp(F[cp])+disp([1,0]*4)
                if isinstance(u,int): segs=[("lit",left+disp(U)*u+disp([0,1,1,0])+SEP+W[m0])]; hs=0; ho=len(left)+15*u+4
                else: segs=[("lit",left),("blk",disp(U),u),("lit",disp([0,1,1,0])+SEP+W[m0])]; hs=2; ho=4
                segs+=[("blk","10","(x + 20)"),("lit","1")]
                vs=["x"]+([] if isinstance(u,int) else ["u"])
                try:
                    lem,used,ev=gen("finalU_raw_%s_%d_%s"%(cp,m0,u if isinstance(u,int) else "g"),segs,hs,ho,'B',vs)
                    add(lem,used)
                except Exception as e: print("FAIL finalU",cp,m0,u,str(e)[:60])
    ch=[]
    for nn,u in chains.items():
        if u[0]=="carryR": ch.append(g.chain_lemma(nn,"carryR",u[1],u[2],u[3],u[4]))
        else: ch.append(g.chain_lemma(nn,u[0],u[1],u[2],u[3]))
    open(sys.argv[1],"w").write("\n".join(out+ch+lems+["end M1RB0RE"])+"\n")
    print(len(lems),"lemmas",list(chains))
    