import sys
sys.path.insert(0,'.')
import gen431 as g
from dtree431 import stop
tape=g.Tape([("lit","0"),("blk","01","x"),("lit","0")],2,0,0)
events,used=g.run(tape,stop)
out=["import M1RB0RE.Hub","","namespace M1RB0RE","","open BusyBeaver SixState Turing",""]
for name,u in used.items():
    nm=name+"_r0"
    if u[0]=="carryR": out.append(g.chain_lemma(nm,"carryR",u[1],u[2],u[3],u[4]))
    else: out.append(g.chain_lemma(nm,u[0],u[1],u[2],u[3]))
lem=g.macro_lemma("reset0_raw",["x"],events)
for name in used: lem=lem.replace(name+" ",name+"_r0 ")
out.append(lem)
out.append("end M1RB0RE")
open(sys.argv[1],"w").write("\n".join(out)+"\n")
print(events[-1][1]); print(list(used))
