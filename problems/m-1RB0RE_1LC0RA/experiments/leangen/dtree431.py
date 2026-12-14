import sys
sys.path.insert(0,'.')
import gen431 as g
def stop(tape,kind):
    if kind!="extend" or tape.state!=0: return False
    s=tape.segs[tape.si][1]; o=tape.off
    return o>=2 and s[o-1]==1 and s[o-2]==0
def attempt(y,p):
    segs=[]
    if p: segs.append(("lit",p[::-1]))
    else: segs.append(("lit","0"))
    if y: segs.append(("lit","1"*y))
    segs+= [("blk","01","(x + 6)"),("lit","0")]
    tape=g.Tape(segs,len(segs)-1,0,0)
    try:
        events,used=g.run(tape,stop,max_steps=20000,allow_peel=True)
        return ("ok",events[-1][1],used)
    except g.ChainFail as e:
        return ("chainfail",str(e))
    except RuntimeError as e:
        return ("err",str(e))
def explore(y,p,depth,out):
    r=attempt(y,p)
    if r[0]=="err" and "symbolic left" in r[1]:
        if depth==0: out.append((y,p,"DEEP")); return
        for b in "01": explore(y,p+b,depth-1,out)
        return
    out.append((y,p,r))
if __name__=="__main__":
    D=int(sys.argv[1])
    for y in (0,1,2):
        out=[]
        explore(y,"",D,out)
        for (yy,p,r) in out:
            if r=="DEEP": print("y",yy,"prefix",p,"DEEP"); continue
            if r[0]=="ok": print("y",yy,"prefix",p,"->",r[1])
            else: print("y",yy,"prefix",p,r[0],r[1][:100])
