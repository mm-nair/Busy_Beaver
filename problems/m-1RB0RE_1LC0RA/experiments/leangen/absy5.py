import sys,re,collections,pickle
sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
g.LEFT[0]='default'
MAXOFF=24
XOFF=int(sys.argv[1]) if len(sys.argv)>1 else 8
FRONT=int(sys.argv[2]) if len(sys.argv)>2 else 2
MAXLV=int(sys.argv[3]) if len(sys.argv)>3 else 5
NONS=[("0","0"),("0","B"),("P","0"),("P","B")]
def LE(s):
    s=s.strip()
    if re.fullmatch(r"\d+",s): return {1:int(s)}
    m=re.fullmatch(r"\((\w+) \+ (\d+)\)",s)
    if m: return {m.group(1):1,1:int(m.group(2))}
    raise ValueError(s)
def add(a,b,k=1):
    r=dict(a)
    for v,c in b.items(): r[v]=r.get(v,0)+k*c
    return {v:c for v,c in r.items() if c!=0 or v==1}
def const(e): return e.get(1,0)
def hasvar(e): return any(v!=1 and c!=0 for v,c in e.items())
MCL=["0","1","2","3","4","M5"]
JCL=["0","S","3","4","5","J6"]
def spec_of(cls,kind):
    if kind=="m":
        return ("sym",5) if cls=="M5" else ("lit",int(cls))
    if cls=="J6": return ("sym",6)
    if cls=="S": return ("lit",2)
    return ("lit",int(cls))
def norm(segs):
    out=[]
    for x in segs:
        if x[0]=="lit" and x[1]=="": continue
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        elif x[0]=="blk" and out and out[-1][0]=="blk":
            m=re.fullmatch(r"\((\w+) \+ (\d+)\)",x[2])
            if int(m.group(2))<1: raise ValueError("adjacent zero-offset blocks")
            out.append(("lit",x[1])); out.append(("blk",x[1],"(%s + %d)"%(m.group(1),int(m.group(2))-1)))
        else: out.append(x)
    return out
def piece(spec,var,word):
    if spec[0]=="lit": return [("lit",word*spec[1])]
    return [("blk",word,"(%s + %d)"%(var,spec[1]))]
def build(levels):
    s=[]
    for i in reversed(range(len(levels))):
        m,j=levels[i]
        s+=[("lit","0")]+piece(j,"j%d"%i,"1")+piece(m,"m%d"%i,"01")
    s+=[("lit","011"),("blk","01","(x + %d)"%XOFF),("lit","0")]
    return norm(s)
def run(levels):
    segs=build(levels)
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=400000,allow_peel=True); return ("ok",ev,used)
    except g.ChainFail as e: return ("chain",str(e))
    except RuntimeError as e: return ("err",str(e))
def tokens(snap):
    segs,si,off,st=snap
    toks=[]
    cur=g.cells(segs[si][1])[:off]
    for c in reversed(cur): toks.append(("c",c))
    for i in range(si-1,-1,-1):
        s=segs[i]
        if s[0]=="lit":
            for c in reversed(g.cells(s[1])): toks.append(("c",c))
        else:
            toks.append(("b",tuple(reversed(g.cells(s[1]))),LE(s[2])))
    return toks
class Amb(Exception):
    def __init__(self,e): self.e=e
def parse_out(toks):
    i=0; toks=list(toks)
    def take_pairs():
        nonlocal i
        cnt={1:0}
        while i<len(toks):
            t=toks[i]
            if t[0]=="b" and t[1]==(1,0): cnt=add(cnt,t[2]); i+=1; continue
            if t[0]=="c" and t[1]==1 and i+1<len(toks) and toks[i+1]==("c",0) and not (i+2<len(toks) and toks[i+2][0]=="b" and toks[i+2][1] in ((0,1),)):
                cnt=add(cnt,{1:1}); i+=2; continue
            break
        return cnt
    def take_ones():
        nonlocal i
        cnt={1:0}
        while i<len(toks):
            t=toks[i]
            if t[0]=="b" and t[1]==(1,): cnt=add(cnt,t[2]); i+=1; continue
            if t[0]=="b" and t[1]==(1,1): cnt=add(cnt,t[2],2); i+=1; continue
            if t==("c",1): cnt=add(cnt,{1:1}); i+=1; continue
            if t[0]=="b" and t[1]==(1,0):
                if const(t[2])>=1:
                    toks[i:i+1]=[("c",1),("c",0),("b",(1,0),add(t[2],{1:-1}))]; continue
                raise Amb(t[2])
            break
        return cnt
    def take_sep():
        nonlocal i
        if i>=len(toks): return "END"
        t=toks[i]
        if t==("c",0): i+=1; return True
        if t[0]=="b" and t[1]==(0,1):
            e=t[2]
            if const(e)>=1:
                e2=add(e,{1:-1}); toks[i:i+1]=[("c",0),("b",(1,0),e2),("c",1)]; i+=1; return True
            raise Amb(e)
        if t[0]=="b" and t[1]==(1,0) : return False
        raise ValueError("bad sep token %s"%(t,))
    x=take_pairs(); y=take_ones(); s=take_sep()
    if s=="END": return x,y,[]
    if s is not True: raise ValueError("no hub separator")
    levels=[]
    while i<len(toks):
        m=take_pairs(); j=take_ones(); s=take_sep()
        if s=="END": levels.append((m,j,"open")); break
        if s is False: raise ValueError("unexpected")
        levels.append((m,j,"closed"))
    return x,y,levels
def classify(e,kind):
    if not hasvar(e):
        v=const(e)
        if kind=="m": return str(v) if v<5 else "M5"
        return {0:"0",1:"ONE",2:"S",3:"3",4:"4",5:"5"}.get(v,"J6")
    c=const(e)
    if kind=="m":
        if c>=5: return "M5"
        raise Amb(e)
    if c>=6: return "J6"
    raise Amb(e)
def refine(levels,e):
    for v,cf in e.items():
        if v==1 or cf<=0: continue
        mm=re.fullmatch(r"([mj])(\d+)",v)
        if not mm: continue
        kind,idx=mm.group(1),int(mm.group(2))
        sp=levels[idx][0 if kind=="m" else 1]
        if sp[0]!="sym" or sp[1]>=MAXOFF: continue
        K=sp[1]
        out=[]
        for val in [("lit",K),("sym",K+1)]:
            nl=list(levels); a,b=nl[idx]
            nl[idx]=(val,b) if kind=="m" else (a,val)
            out.append(nl)
        return out
    return None
def chainsplit(levels):
    for idx in range(len(levels)):
        for k in (0,1):
            sp=levels[idx][k]
            if sp[0]=="sym" and sp[1]<MAXOFF:
                K=sp[1]
                outs=[]
                for val in [("lit",K),("sym",K+1)]:
                    nl=list(levels); a,b=nl[idx]
                    nl[idx]=(val,b) if k==0 else (a,val)
                    outs.append(nl)
                return outs
    return None
LEAVES=[]; PROBLEMS=[]
def y2_succ(levels,depth=0,chaindepth=0):
    r=run(levels)
    if r[0]=="err" and "symbolic left" in r[1]:
        PROBLEMS.append(("LEFT?",levels)); return []
    if r[0]=="chain" or (r[0]=="err" and "no left chain" in r[1]):
        mv=re.search(r"var \((\w+) \+ (\d+)\)",r[1])
        sp=None
        if mv and mv.group(1)!="x":
            sp=refine(levels,{mv.group(1):1,1:0})
        if mv and mv.group(1)=="x":
            PROBLEMS.append(("XCHAIN",levels,r[1][:80])); return []
        if sp is None: sp=chainsplit(levels)
        if not sp or chaindepth>30: PROBLEMS.append(("CHAIN",levels,r[1][:60])); return []
        res=[]
        for nl in sp: res+=y2_succ(nl,depth,chaindepth+1)
        return res
    if r[0]!="ok": PROBLEMS.append(("ERR",levels,r[1][:60])); return []
    ev=r[1]
    if ev[-1][0]!="end": PROBLEMS.append(("NOEND",levels,ev[-1][0])); return []
    toks=tokens(ev[-1][1])
    try:
        x,y,outlv=parse_out(toks)
        cls=[]
        for (m,j,st) in outlv:
            cls.append((classify(m,"m"),classify(j,"j") if st=="closed" else ("OPEN" if not hasvar(j) and const(j)==0 else classify(j,"j")),st))
    except Amb as a:
        sp=refine(levels,a.e)
        if not sp: PROBLEMS.append(("AMB",levels,a.e)); return []
        res=[]
        for nl in sp: res+=y2_succ(nl,depth,chaindepth)
        return res
    except ValueError as e:
        PROBLEMS.append(("PARSE",levels,str(e))); return []
    if cls and cls[-1][2]=="open":
        last=cls[-1]
        cls=cls[:-1]+[(last[0], "0" if last[1]=="OPEN" else last[1],"closed")]
    merged=[]
    k=0
    cl=[(a,b) for a,b,_ in cls]
    while k<len(cl):
        a,b=cl[k]
        if b=="ONE":
            if k+1<len(cl):
                nm=cl[k+1][0]; 
                tot=int(a if a!="M5" else 5)+1+int(nm if nm!="M5" else 5)
                cl[k+1]=(str(tot) if tot<5 else "M5",cl[k+1][1]); k+=1; continue
            tot=int(a if a!="M5" else 5)+1
            merged.append((str(tot) if tot<5 else "M5","0")); k+=1; continue
        merged.append((a,b)); k+=1
    LEAVES.append((levels,x,y,merged))
    while merged and merged[-1]==("0","0"): merged=merged[:-1]
    if len(merged)>MAXLV: PROBLEMS.append(("TOOMANY",levels,merged)); return []
    return [tuple(merged)]
def strip_succ(st):
    if not st: return [()]
    (m1,j1)=st[0]; rest=tuple(st[1:])
    if m1=="M5": return [(("4",j1),)+rest,(("M5",j1),)+rest]
    if m1!="0": return [((str(int(m1)-1),j1),)+rest]
    return [rest]
if __name__=="__main__":
    CLS=[(m,j) for m in ("0","P") for j in ("0","S","B")]
    start=[()]
    seen={}; dq=collections.deque(start)
    for s in start: seen[s]=None
    while dq:
        st=dq.popleft()
        lv=[(spec_of(a,"m"),spec_of(b,"j")) for a,b in st] or [(("lit",0),("lit",0))]
        succ=y2_succ(lv)+strip_succ(st)
        for s2 in succ:
            s2=tuple(s2)
            if s2 not in seen: seen[s2]=st; dq.append(s2)
        print("state",st,"succ",len(set(succ)),"leaves so far",len(LEAVES),"problems",len(PROBLEMS),flush=True)
    print("STATES",len(seen),"LEAVES",len(LEAVES),"PROBLEMS",len(PROBLEMS))
    for p in PROBLEMS[:30]: print(p)
    pickle.dump((seen,LEAVES,PROBLEMS),open('absy5_%d_%d.pkl'%(XOFF,FRONT),'wb'))
    