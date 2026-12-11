import sys
sys.path.insert(0,'.')
import gen431 as g
g.RIGHT[0]="r"
def fmt(s): return ' '.join((x[1]+'^'+x[2]) if x[0]=='blk' else '['+x[1]+']' for x in s)
def step(a,first):
    lead=first
    if a=="sym": segs=[("lit",lead),("blk","01","(m + 5)"),("lit","01010"+"01010")]
    else: segs=[("lit",lead+"01"*a+"01010"+"01010")]
    t=g.Tape(segs,0,0,1)
    target_len=None
    def w(tp):
        sg=tp.segs[tp.si][1]
        return tp.si==len(tp.segs)-1 and tp.state==1 and tp.off==len(tp.segs[-1][1])-10 if a=="sym" else (tp.si==0 and tp.state==1 and tp.off==len(lead)+2*a+5 )
    g.WATCH[0]=w
    try:
        ev,used=g.run(t,lambda tp,k:False,max_steps=20000,allow_peel=True)
    except Exception as e: return ("ERR",str(e)[:80])
    return ("ok",fmt(ev[-1][1][0]),ev[-1][1][1:])
for a in ["sym"]+list(range(1,9)):
    print("a",a,step(a,"01010"))
