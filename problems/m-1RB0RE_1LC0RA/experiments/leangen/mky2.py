import sys
sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
g.LEFT[0]="default"
def gen(name,segs,variables,suffix):
    t=g.Tape(segs,len(segs)-1,0,0)
    ev,used=g.run(t,stop,max_steps=200000,allow_peel=True)
    lem=g.macro_lemma(name,variables,ev)
    chains=[]
    for cname,u in used.items():
        nn=cname+suffix
        if u[0]=="carryR": chains.append(g.chain_lemma(nn,"carryR",u[1],u[2],u[3],u[4]))
        else: chains.append(g.chain_lemma(nn,u[0],u[1],u[2],u[3]))
        lem=lem.replace(cname+" ",nn+" ")
    return chains,lem,ev
if __name__=="__main__":
    ch,lem,ev=gen("y2_A_raw",[("lit","0"),("blk","1","(b + 6)"),("lit","1"),("blk","01","(a + 8)"),("lit","011"),("blk","01","(x + 8)"),("lit","0")],["a","b","x"],"_y2A")
    out=["import M1RB0RE.Reset0","","namespace M1RB0RE","","open BusyBeaver SixState Turing",""]+ch+[lem,"end M1RB0RE"]
    open(sys.argv[1],"w").write("\n".join(out)+"\n")
    print(lem[:600])
