import sys
sys.path.insert(0,'.')
import gen431 as g
g.RIGHT[0]="r"
def fmt(s): return ' '.join((x[1]+'^'+x[2]) if x[0]=='blk' else '['+x[1]+']' for x in s)
def unit(n):
    if n=="sym":
        segs=[("lit","0101010"),("blk","01","(n + 5)"),("lit","0101010"),("blk","01","(q + 8)"),("lit","0101010")]
    else:
        segs=[("lit","0101010"+"01"*n+"0101010"),("blk","01","(q + 8)"),("lit","0101010")]
    t=g.Tape(segs,0,0,1)
    last=len(segs)-1
    g.WATCH[0]=lambda tp: tp.si==last and tp.off==0 and tp.state==1
    try:
        ev,used=g.run(t,lambda tp,k:False,max_steps=40000,allow_peel=True)
    except Exception as e: return ("ERR",str(e)[:70])
    return [(e[0],fmt(e[1][0]),e[1][1:]) for e in ev]
for n in ["sym"]+list(range(0,7)):
    r=unit(n)
    if r[0]=="ERR": print(n,r); continue
    print("n",n,"->",r[-1])
