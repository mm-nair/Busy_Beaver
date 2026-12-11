import sys,re; sys.path.insert(0,'.')
import gen431b as g
import tgen
out=["import M1RB0RE.StackRun","","namespace M1RB0RE","","open BusyBeaver SixState Turing",""]
chains={}; lems=[]
def tag(v): return str(v) if isinstance(v,int) else "g"
for mX in (0,1,"(m + 2)"):
    for jX in (0,3,4,5,"(j + 6)"):
        for nd in (3,4,"(k + 5)"):
            segs,ev,used=tgen.run(mX,jX,nd)
            if ev[-1][0]=="end" and ev[-2][0] in ("chainL","chainR"): ev=ev[:-1]
            vs=[v for v,s in (("m",mX),("j",jX),("k",nd)) if not isinstance(s,int)]
            name="turn_raw_%s_%s_%s"%(tag(mX),tag(jX),tag(nd))
            lem=g.macro_lemma(name,vs,ev)
            for cn,u in used.items():
                nn=cn+"_tn"; chains[nn]=u; lem=lem.replace(cn+" ",nn+" ")
            lems.append(lem)
ch=[]
for nn,u in chains.items():
    if u[0]=="carryR": ch.append(g.chain_lemma(nn,"carryR",u[1],u[2],u[3],u[4]))
    else: ch.append(g.chain_lemma(nn,u[0],u[1],u[2],u[3]))
open(sys.argv[1],"w").write("\n".join(out+ch+lems+["end M1RB0RE"])+"\n")
print(len(lems),"lemmas",list(chains))
