import sys
sys.path.insert(0,'.')
import gen431 as g
g.RIGHT[0]="r"
def step(a,rprefix):
    segs=[("lit","1")]
    if a=="sym": segs.append(("blk","10","(m + 3)"))
    else: segs[0]=("lit","1"+"10"*a)
    segs.append(("lit","1"))
    if rprefix=="STD": segs.append(("blk","01","(k + 2)"))
    else: segs[-1]=("lit","1"+rprefix)
    t=g.Tape(segs,len(segs)-(1 if rprefix!="STD" else 2),0,0)
    sep_si=0
    g.WATCH[0]=lambda tp: tp.si==0 and tp.off==0 and tp.state==0
    try:
        ev,used=g.run(t,lambda tp,k:False,max_steps=20000,allow_peel=True)
    except Exception as e: return ("ERR",str(e)[:80])
    end=ev[-1]
    return ("ok",end[1])
for a in ["sym"]+list(range(1,8)):
    for rp in ["STD"]:
        r=step(a,rp)
        print("a",a,"rprefix",rp,"->",r[0], (' '.join((x[1]+'^'+x[2]) if x[0]=='blk' else '['+x[1]+']' for x in r[1][0]), r[1][1:]) if r[0]=="ok" else r[1])
