import sys,re; sys.path.insert(0,'.')
import gen431b as g
import rgen
def P(spec,word):
    if isinstance(spec,int): return [("lit",word*spec)]
    return [("blk",word,spec)]
def turn_segs(mX,jX):
    left=[("lit","0")]+P(jX,"1")+([] if mX==0 else P(mX,"01"))
    segs=[]
    for x in left:
        if x[0]=="lit" and x[1]=="": continue
        if x[0]=="blk" and segs and segs[-1][0]=="blk":
            mm=re.fullmatch(r"\((\w+) \+ (\d+)\)",x[2]); segs.append(("lit",x[1])); segs.append(("blk",x[1],"(%s + %d)"%(mm.group(1),int(mm.group(2))-1)))
        elif x[0]=="lit" and segs and segs[-1][0]=="lit": segs[-1]=("lit",segs[-1][1]+x[1])
        else: segs.append(x)
    if segs[-1][0]=="blk":
        mm=re.fullmatch(r"\((\w+) \+ (\d+)\)",segs[-1][2]); segs[-1]=("blk","01","(%s + %d)"%(mm.group(1),int(mm.group(2))-1)); segs.append(("lit","01"))
    hs=len(segs)-1; ho=len(segs[-1][1])-1
    segs.append(("lit",""))
    return segs,hs,ho
def tag(v): return str(v) if isinstance(v,int) else "g"
if __name__=="__main__":
    out=["import M1RB0RE.End","","namespace M1RB0RE","","open BusyBeaver SixState Turing",""]
    chains={}; lems=[]; summary=[]
    for mX in (0,1,"(m + 2)"):
        for jX in (0,3,4,5,"(j + 6)"):
            g.LEFT[0]='l'; g.RIGHT[0]='r'; g.STOPLEFT[0]=False
            segs,hs,ho=turn_segs(mX,jX)
            t=g.Tape(segs,hs,ho,1)
            g.WATCH[0]=lambda t: t.si==len(t.segs)-1 and t.off==0 and len(t.segs[-1][1])==0
            ev,used=g.run(t,lambda t,k:False,max_steps=10000,allow_peel=True)
            if ev[-1][0]=="end" and ev[-2][0] in ("chainL","chainR"): ev=ev[:-1]
            vs=[v for v,s in (("m",mX),("j",jX)) if not isinstance(s,int)]
            name="turn2_raw_%s_%s"%(tag(mX),tag(jX))
            lem=g.macro_lemma(name,vs,ev)
            for cn,u in used.items():
                nn=cn+"_t2"; chains[nn]=u; lem=lem.replace(cn+" ",nn+" ")
            lems.append(lem); summary.append((name,ev[-1][1][3]))
    rgen.CARRY['A']=('A','011')
    for n,tg in ((3,'3'),(4,'4'),("(k + 5)","g")):
        segs,ev,used=rgen.run('A',n)
        if ev[-1][0]=="end" and ev[-2][0] in ("chainL","chainR"): ev=ev[:-1]
        name="rstep_raw_ca_%s"%tg
        lem=g.macro_lemma(name,["k"] if tg=="g" else [],ev)
        for cn,u in used.items():
            nn=cn+"_t2"; chains[nn]=u; lem=lem.replace(cn+" ",nn+" ")
        lems.append(lem); summary.append((name,ev[-1][1][3]))
    ch=[]
    for nn,u in chains.items():
        if u[0]=="carryR": ch.append(g.chain_lemma(nn,"carryR",u[1],u[2],u[3],u[4]))
        else: ch.append(g.chain_lemma(nn,u[0],u[1],u[2],u[3]))
    open(sys.argv[1],"w").write("\n".join(out+ch+lems+["end M1RB0RE"])+"\n")
    for s in summary: print(s)
    