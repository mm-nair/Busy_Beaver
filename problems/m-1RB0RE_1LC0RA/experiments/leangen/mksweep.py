import sys
sys.path.insert(0,'.')
import gen431 as g
from sweep431 import stop
tape=g.Tape([("lit","0"),("blk","1","y"),("lit","111"),("blk","01","x"),("lit","0")],4,0,0)
events,used=g.run(tape,stop)
out=["import BusyBeaver.Basic","import BusyBeaver.Bridge","","namespace M1RB0RE","","open BusyBeaver SixState Turing","",
"def mirrorMachine : ConjectureMachines.Machine 6 2 :=",'  load_rle_machine% "1LB0LE_1RC0LA_0RD1RB_1RA1RE_0RB0RF_1RD---"',"",
"abbrev target : Machine (Fin 2) (Fin 6) :=","  mirrorMachine.toBB",""]
for name,u in used.items():
    if u[0]=="carryR": out.append(g.chain_lemma(name,"carryR",u[1],u[2],u[3],u[4]))
    else: out.append(g.chain_lemma(name,u[0],u[1],u[2],u[3]))
out.append(g.macro_lemma("sweep_raw",["x","y"],events))
out.append("end M1RB0RE")
open(sys.argv[1],"w").write("\n".join(out)+"\n")
