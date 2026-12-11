import sys,re; sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
import mkturn2
SEP="1010100"; SN="ABCDEF"
W={0:"100",1:"10100",2:SEP,3:"10"+SEP,4:"1010"+SEP}
CTX={'cg':[], 'cd':[1,0,1,0], 'cb':[0,1,1,0], 'ca':[1,1,0]}
ST={'cg':'C','cd':'D','cb':'B','ca':'A'}
LIT={('cg',3):[1,0,1,0,1,0,1,1,1],('cg',4):[1,0,1,0,1,0,1,0,1,1,1],('cd',3):[1,0,1,0,1,0,0,1,0,1,0,1,0],('cd',4):[1,0,1,0,1,0,1,0,0,1,0,1,0,1,0],('cb',3):[1,0,1,0,1,0,1,1,0,1,0,1,0],('cb',4):[1,0,1,0,1,0,1,0,1,1,0,1,0,1,0],('ca',3):[1,0]*8,('ca',4):[1,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0]}
TAIL={'cg':[1,0]*7+[1,1,1],'cd':[1,0]*7+[0,1,0,1,0,1,0],'cb':[1,0]*7+[1,1,0,1,0,1,0],'ca':[1,0]*8}
U=[1,0]*4+[1,1,0,1,0,1,0]
def nextC(c,n):
    if c=='ca': return 'cg'
    return 'cd' if n==3 else ('cb' if n==4 else 'cg')
def d(lst): return ''.join(map(str,lst[::-1]))
def piece(c,n,var):
    if n in (3,4): return [("lit",d(LIT[(c,n)]))]
    return [("lit",d(TAIL[c])),("blk","11",var)]
TURN={}
def turn_items():
    for mX in (0,1,"(m + 2)"):
        for jX in (0,3,4,5,"(j + 6)"):
            g.LEFT[0]='l'; g.RIGHT[0]='r'; g.STOPLEFT[0]=False; g.CARRYL[0]=False
            segs,hs,ho=mkturn2.turn_segs(mX,jX)
            t=g.Tape(segs,hs,ho,1)
            g.WATCH[0]=lambda t: t.si==len(t.segs)-1 and t.off==0 and len(t.segs[-1][1])==0
            ev,used=g.run(t,lambda t,k:False,max_steps=10000,allow_peel=True)
            snap=ev[-1][1]; segs2,si,off,st=snap
            left=[(s[0],s[1])+((s[2],) if s[0]=="blk" else ()) for s in segs2[:si]]
            c={'C':'cg','A':'ca'}[st]
            TURN[(str(mX),str(jX))]=(left,c)
turn_items()
def merge(segs):
    out=[]
    for x in segs:
        if x[0]=="lit" and x[1]=="": continue
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        elif x[0]=="blk" and out and out[-1][0]=="blk":
            mm=re.fullmatch(r"\((\w+) \+ (\d+)\)",x[2]); out.append(("lit",x[1])); out.append(("blk",x[1],"(%s + %d)"%(mm.group(1),int(mm.group(2))-1)))
        else: out.append(x)
    return out
def attempt(c,m0,hist):
    g.LEFT[0]='l'; g.RIGHT[0]='default'; g.WATCH[0]=None; g.STOPLEFT[0]=False; g.CARRYL[0]=False
    left=[]
    for item in hist: left=item[0]+left
    left=merge(left+[("lit",d(CTX[c]))])
    if not left: left=[("lit","")]
    if left[-1][0]!="lit": left.append(("lit",""))
    hs=len(left)-1; ho=len(left[-1][1])
    segs=left[:-1]+[("lit",left[-1][1]+SEP+W[m0]),("blk","10","(x + 20)"),("lit","1")]
    if segs[0]==("lit",""): segs=segs[1:]; hs-=1
    t=g.Tape(segs,hs,ho,SN.index(ST[c]))
    try:
        ev,used=g.run(t,stop,max_steps=200000,allow_peel=True); return ("ok",ev,used,segs,hs,ho)
    except g.ChainFail as e: return ("chain",str(e))
    except RuntimeError as e: return ("err",str(e))
leaves=[]; fails=[]
def subst(hist,old,new):
    out=[]
    for segs,cl,lab in hist:
        ns=[]
        for s in segs:
            if s[0]=="blk" and s[2]==old:
                if isinstance(new,int): ns.append(("lit",s[1]*new))
                else: ns.append(("blk",s[1],new))
            else: ns.append(s)
        out.append((merge(ns),cl,lab))
    return out
def explore(c,m0,hist,depth):
    r=attempt(c,m0,hist)
    if r[0]=="ok": leaves.append((c,m0,[h[2] for h in hist],hist)); return
    msg=r[1]
    mv=re.search(r"var \((\w+) \+ (\d+)\)",msg)
    if mv and mv.group(1) not in ("x",) and int(mv.group(2))<8 and r[0] in ("chain","err") and "symbolic left" not in msg:
        v,K=mv.group(1),int(mv.group(2)); old="(%s + %d)"%(v,K)
        explore(c,m0,subst(hist,old,K),depth); explore(c,m0,subst(hist,old,"(%s + %d)"%(v,K+1)),depth); return
    if "symbolic left" in msg:
        if depth==0 and not (hist and hist[-1][2].startswith("TURN")): fails.append((c,m0,[h[2] for h in hist],"DEEP")); return
        target=hist[-1][1] if hist else c
        if hist and hist[-1][2].startswith("TURN"):
            if hist[-1][2].count("+T")>=2: fails.append((c,m0,[h[2] for h in hist],"PAST-TURN2")); return
            for tm in (0,1,"(p%d + 2)"%len(hist)):
                for tj in (0,2,3,4,5,"(q%d + 6)"%len(hist)):
                    if tj==2 and not (isinstance(tm,str)): continue
                    lvl=[("lit","0")]+([("blk","1",tj)] if isinstance(tj,str) else [("lit","1"*tj)])+([] if tm==0 else ([("lit","01")] if tm==1 else [("lit","01"),("blk","01",tm.replace("+ 2)","+ 1)"))]))
                    if tj==2: lvl=[("lit","011"),("lit","01010101"),("blk","01",tm.replace("+ 2)","+ 1)"))]
                    segs0,cl,lab=hist[-1]
                    nh=hist[:-1]+[(merge(lvl+segs0),cl,lab+"+T(%s,%s)"%(tm,tj))]
                    explore(c,m0,nh,depth)
            return
        for cp in ('cg','cd','cb','ca'):
            for n in (3,4,"g"):
                if nextC(cp,9 if n=="g" else n)!=target: continue
                if target=='cb' and n==4 and cp=='cb': continue
                var="(k%d + 2)"%len(hist)
                explore(c,m0,hist+[(piece(cp,n,var),cp,"%s%s"%(cp,n))],depth-1)
        if target=='cb':
            for cp in ('cg','cd'):
                for u in (1,"(u + 2)"):
                    blk=[("lit",d(U)*u)] if isinstance(u,int) else [("blk",d(U),u)]
                    explore(c,m0,hist+[(blk,'cb',"U%s"%u),(piece(cp,4,None),cp,"%s4"%cp)],depth-1)
        for key,(left,tc) in TURN.items():
            if tc==target: explore(c,m0,hist+[(left,tc,"TURN%s"%(key,))],0)
        return
    fails.append((c,m0,[h[2] for h in hist],msg[:60]))
if __name__=="__main__":
    for c in CTX:
        for m0 in range(5):
            explore(c,m0,[],3)
    print("leaves",len(leaves),"fails",len(fails))
    for f in fails[:40]: print("FAIL",f)
    import pickle; pickle.dump([(a,b,cc) for a,b,cc,_ in leaves],open('fleaves.pkl','wb'))
