import sys
sys.path.insert(0,'.')
import gen431 as g
def gen_step(name,segs,si,off,state,variables,watch,suffix):
    g.RIGHT[0]="r"; g.WATCH[0]=watch
    tape=g.Tape(segs,si,off,state)
    ev,used=g.run(tape,lambda t,k:False,max_steps=20000,allow_peel=True)
    if ev[-1][0]=="end" and ev[-2][0] in ("chainL","chainR"): ev=ev[:-1]
    lem=g.macro_lemma(name,variables,ev)
    chains=[]
    for cname,u in used.items():
        nn=cname+suffix
        if u[0]=="carryR": chains.append(g.chain_lemma(nn,"carryR",u[1],u[2],u[3],u[4]))
        else: chains.append(g.chain_lemma(nn,u[0],u[1],u[2],u[3]))
        lem=lem.replace(cname+" ",nn+" ")
    return chains,lem,ev
out=["import M1RB0RE.Reset0","","namespace M1RB0RE","","open BusyBeaver SixState Turing",""]
ch,lem,ev=gen_step("scanL_step",[("lit","1"),("blk","10","(m + 1)"),("lit","1"),("blk","01","(k + 2)")],2,0,0,["m","k"],lambda t: t.si==0 and t.state==0,"_sc")
chR,lemR,evR=gen_step("scanR_step",[("lit","0101010"),("blk","01","(n + 5)"),("lit","")],0,0,1,["n"],lambda t: t.si==2,"_scR")
conv="""theorem left_head_eq (q : Fin 6) (a : Fin 2) (l R : ListBlank (Fin 2)) :
    ((ListBlank.cons a l) <{{q}} R) = (l {{q}}> (ListBlank.cons a R)) := by
  simp [ListBlank.head_cons, ListBlank.tail_cons]
"""
out+=[conv]+ch+[lem]+chR+[lemR,"end M1RB0RE"]
open(sys.argv[1],"w").write("\n".join(out)+"\n")
