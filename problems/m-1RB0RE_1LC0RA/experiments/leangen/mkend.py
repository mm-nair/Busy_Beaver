import sys; sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
g.LEFT[0]='l'; g.RIGHT[0]='default'; g.WATCH[0]=None
t=g.Tape([("lit","1")],0,0,2)
ev,used=g.run(t,stop,max_steps=1000)
print(g.render(ev[0][1],ev[0][2])); print(g.render(ev[-1][1],ev[-1][2]))
lem=g.macro_lemma("end_raw",[],ev)
out=["import M1RB0RE.Turn","","namespace M1RB0RE","","open BusyBeaver SixState Turing","",lem,"end M1RB0RE"]
open(sys.argv[1],"w").write("\n".join(out)+"\n")
