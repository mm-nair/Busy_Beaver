import sys; sys.path.insert(0,'.')
import gen431b as g
import rgen
out=["import M1RB0RE.Stack","","namespace M1RB0RE","","open BusyBeaver SixState Turing",""]
chains={}
names={'Cg':'cg','D':'cd','B':'cb'}
for c in rgen.CARRY:
    for n,tag in ((3,'3'),(4,'4'),("(k + 5)","g")):
        segs,ev,used=rgen.run(c,n)
        if ev[-1][0]=="end" and ev[-2][0] in ("chainL","chainR"): ev=ev[:-1]
        name="rstep_raw_%s_%s"%(names[c],tag)
        lem=g.macro_lemma(name,["k"] if tag=="g" else [],ev)
        for cn,u in used.items():
            nn=cn+"_rs"
            chains[nn]=u
            lem=lem.replace(cn+" ",nn+" ")
        out.append(lem)
ch=[]
for nn,u in chains.items():
    if u[0]=="carryR": ch.append(g.chain_lemma(nn,"carryR",u[1],u[2],u[3],u[4]))
    else: ch.append(g.chain_lemma(nn,u[0],u[1],u[2],u[3]))
out=out[:6]+ch+out[6:]+["end M1RB0RE"]
open(sys.argv[1],"w").write("\n".join(out)+"\n")
print(list(chains))
