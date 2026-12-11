import sys,re; sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
SEP="1010100"; SN="ABCDEF"
W={0:"100",1:"10100",2:SEP,3:"10"+SEP,4:"1010"+SEP}
CTX={'cg':[], 'cd':[1,0,1,0], 'cb':[0,1,1,0], 'ca':[1,1,0]}
ST={'cg':'C','cd':'D','cb':'B','ca':'A'}
def nextC(c,n):
    if c=='ca': return 'cg'
    return 'cd' if n==3 else ('cb' if n==4 else 'cg')
def routL(c,n,var):
    lit={('cg',3):[1,0,1,0,1,0,1,1,1],('cg',4):[1,0,1,0,1,0,1,0,1,1,1],('cd',3):[1,0,1,0,1,0,0,1,0,1,0,1,0],('cd',4):[1,0,1,0,1,0,1,0,0,1,0,1,0,1,0],('cb',3):[1,0,1,0,1,0,1,1,0,1,0,1,0],('cb',4):[1,0,1,0,1,0,1,0,1,1,0,1,0,1,0],('ca',3):[1,0]*8,('ca',4):[1,1,1]+[0,1]*7+[0]}
    if isinstance(n,int): return [("L",lit[(c,n)])]
    tail={'cg':[1,0]*7+[1,1,1],'cd':[1,0]*7+[0,1,0,1,0,1,0],'cb':[1,0]*7+[1,1,0,1,0,1,0],'ca':[1,0]*8}[c]
    return [("B",[1,1],var),("L",tail)]
def disp_pieces(hist):
    segs=[]
    for item in reversed(hist):
        for p in reversed(item):
            if p[0]=="L": segs.append(("lit",''.join(map(str,p[1][::-1]))))
            else: segs.append(("blk",''.join(map(str,p[1][::-1])),p[2]))
    out=[]
    for x in segs:
        if x[0]=="lit" and x[1]=="": continue
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        else: out.append(x)
    return out
def attempt(c,m0,hist):
    g.LEFT[0]='l'; g.RIGHT[0]='default'; g.WATCH[0]=None; g.STOPLEFT[0]=False
    left=disp_pieces(hist)
    ctxd=''.join(map(str,CTX[c][::-1]))
    if left and left[-1][0]=="lit": left[-1]=("lit",left[-1][1]+ctxd)
    else: left.append(("lit",ctxd))
    if left[-1][1]=="" : left[-1]=("lit","")
    hs=len(left)-1; ho=len(left[-1][1])
    segs=left[:-1]+[("lit",left[-1][1]+SEP+W[m0]),("blk","10","(x + 20)"),("lit","1")]
    segs=[s for s in segs if not (s[0]=="lit" and s[1]=="")] if True else segs
    hs=len(segs)-3; ho=len(segs[-3][1])-len(SEP+W[m0])
    t=g.Tape(segs,hs,ho,SN.index(ST[c]))
    try:
        ev,used=g.run(t,stop,max_steps=200000,allow_peel=True); return ("ok",ev,used,segs,hs,ho)
    except g.ChainFail as e: return ("chain",str(e))
    except RuntimeError as e: return ("err",str(e))
leaves=[]; fails=[]
cnt=[0]
def explore(c,m0,hist,depth):
    r=attempt(c,m0,hist)
    if r[0]=="ok": leaves.append((c,m0,hist)); return
    msg=r[1]
    mv=re.search(r"var \((\w+) \+ (\d+)\)",msg)
    if mv and mv.group(1)!="x" and int(mv.group(2))<8:
        v,K=mv.group(1),int(mv.group(2))
        for val in [K,"(%s + %d)"%(v,K+1)]:
            nh=[[ (p[0],p[1],(val if p[2]=="(%s + %d)"%(v,K) else p[2])) if p[0]=="B" else p for p in item] for item in hist]
            nh2=[]
            for item in nh:
                it=[]
                for p in item:
                    if p[0]=="B" and isinstance(p[2],int): it.append(("L",p[1]*p[2]))
                    else: it.append(p)
                nh2.append(it)
            explore(c,m0,nh2,depth)
        return
    if "symbolic left" in msg:
        if depth==0: fails.append((c,m0,hist,"DEEP")); return
        cur=c if not hist else hist[-1][0][3] if False else None
        target=c if not hist else HCARRY[id(hist[-1])]
        for cp in ('cg','cd','cb','ca'):
            for n in (3,4,"g"):
                if nextC(cp,n if n!="g" else 9)!=target: continue
                var="(k%d + 2)"%len(hist)
                item=routL(cp,n if n!="g" else None,var) if n=="g" else routL(cp,n,None)
                HCARRY[id(item)]=cp
                explore(c,m0,hist+[item],depth-1)
        fails.append((c,m0,hist,"TURN-ctx"))
        return
    fails.append((c,m0,hist,msg[:60]))
HCARRY={}
if __name__=="__main__":
    for c in CTX:
        for m0 in range(5):
            explore(c,m0,[],3)
    print("leaves",len(leaves),"fails",len(fails))
    for f in fails[:30]: print("FAIL",f[0],f[1],len(f[2]),f[3])
