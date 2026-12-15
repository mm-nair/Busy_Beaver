import sys, json
sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__file__),'..','sat'))
from certpy import *
from ctlsat import parse
def closure_from(M,dL,dR,start):
    T=parse(M); nL=len(dL); nR=len(dR)
    predL=[[[] for _ in range(2)] for _ in range(nL)]
    for p in range(nL):
        for a in range(2): predL[dL[p][a]][a].append(p)
    predR=[[[] for _ in range(2)] for _ in range(nR)]
    for q in range(nR):
        for a in range(2): predR[dR[q][a]][a].append(q)
    seen={start}; st=[start]
    while st:
        p,s,a,q=st.pop()
        tr=T[(s,a)]
        if tr is None: return None
        b,dr,s2=tr
        if dr=='R': nxt=[(dL[p][b],s2,a2,q2) for a2 in (0,1) for q2 in predR[q][a2]]
        else: nxt=[(p2,s2,a2,dR[q][b]) for a2 in (0,1) for p2 in predL[p][a2]]
        for t in nxt:
            if t not in seen: seen.add(t); st.append(t)
    return sorted(seen)
def gen(M,ns,dL,dR,N0,outpath):
    eng=Engine(M,dflt=True)
    c=(0,True,(),()); ins=[]
    for _ in range(N0):
        c2=eng.symstep(c)
        assert c2 is not None
        c=c2; ins.append('.step')
    q,dr,Ls,Rs=c
    lw=[s[0][0] for s in Ls]; rw=[s[0][0] for s in Rs]
    def pack(left,A):
        if len(A)>=2:
            ins.append('.rw %s 0 (.pack %d)'%('true' if left else 'false',len(A)))
            return (((tuple(x[0][0] for x in A)),L(1)),)
        return A
    Ls2=pack(True,Ls); Rs2=pack(False,Rs)
    sc0=(q,dr,Ls2,Rs2); ins.append('.done')
    if dr:
        head=rw[0] if rw else 0; rtail=rw[1:]; lt=lw
    else:
        head=lw[0] if lw else 0; lt=lw[1:]; rtail=rw
    def rd(d,w):
        x=0
        for sym in reversed(w): x=d[x][sym]
        return x
    start=(rd(dL,lt),q,head,rd(dR,rtail))
    acc=closure_from(M,dL,dR,start)
    if acc is None: raise Exception('closure reaches halt')
    nL=len(dL); nR=len(dR)
    L_lines=[]
    lst=lambda w: '['+', '.join(map(str,w))+']'
    out=f'''import BusyBeaver.Basic
import BusyBeaver.Bridge
import BusyBeaver.Cert
import BusyBeaver.Calculi.CtlCertificate

namespace {ns}

open BusyBeaver Turing

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "{M}"

abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

def dLTable : List (Fin {nL}) := {lst([dL[p][a] for p in range(nL) for a in range(2)])}

def dL (p : Fin {nL}) (a : Fin 2) : Fin {nL} := dLTable.getD (2 * p.val + a.val) 0

def dRTable : List (Fin {nR}) := {lst([dR[p][a] for p in range(nR) for a in range(2)])}

def dR (p : Fin {nR}) (a : Fin 2) : Fin {nR} := dRTable.getD (2 * p.val + a.val) 0

def acc : List (Fin {nL} × Fin 6 × Fin 2 × Fin {nR}) := [
  {', '.join('(%d, %d, %d, %d)'%t for t in acc)}]

theorem hL : dL 0 0 = 0 := by decide

theorem hR : dR 0 0 = 0 := by decide

theorem closure_ok : acc.all (CtlCert.closureOk target dL dR acc) = true := by decide +kernel

def startSC : Cert.SC := {sc_lean(sc0)}

def initPf : List Cert.Ins := [{', '.join(ins)}]

def startCfg : Cfg (Fin 2) (Fin 6) :=
  ⟨some {q}, ⟨{head}, ListBlank.mk {lst(lt)}, ListBlank.mk {lst(rtail)}⟩⟩

theorem init_reaches_start : (init []) [target]⊢* startCfg :=
  Cert.checkInit_sound target [] startSC initPf rfl (fun _ => 0)

theorem start_inv : CtlCert.ctlInv dL hL dR hR acc startCfg := by
  refine ⟨{q}, rfl, ?_⟩
  show (CtlCert.readBlank dL hL (ListBlank.mk {lst(lt)}), ({q} : Fin 6), ({head} : Fin 2),
    CtlCert.readBlank dR hR (ListBlank.mk {lst(rtail)})) ∈ acc
  rw [CtlCert.readBlank_mk, CtlCert.readBlank_mk]
  decide

theorem is_not_halt : IsNotHalt target :=
  IsNotHalt.of_reachesPlus_invariant (P := CtlCert.ctlInv dL hL dR hR acc) init_reaches_start
    start_inv (fun c hc => by
      obtain ⟨c', hs, hc'⟩ := CtlCert.ctlInv_step target dL hL dR hR acc closure_ok c hc
      exact ⟨c', ⟨1, Nat.one_pos, by rw [multiStep_one, hs]⟩, hc'⟩)

end {ns}
'''
    open(outpath,'w').write(out)
    return len(acc)
if __name__=='__main__':
    M=sys.argv[1]; ns=sys.argv[2]; dLf=json.loads(sys.argv[3]); dRf=json.loads(sys.argv[4]); N0=int(sys.argv[5]); outp=sys.argv[6]
    nL=len(dLf)//2; nR=len(dRf)//2
    dL=[[dLf[2*p],dLf[2*p+1]] for p in range(nL)]; dR=[[dRf[2*p],dRf[2*p+1]] for p in range(nR)]
    print('acc',gen(M,ns,dL,dR,N0,outp))
