import sys
sys.path.insert(0,'.')
import gen431 as g
g.RIGHT[0]="r"
def fmt(s): return ' '.join((x[1]+'^'+x[2]) if x[0]=='blk' else '['+x[1]+']' for x in s)
def unit(c,st,nextunit="0101010"):
    if c=="sym":
        segs=[("lit","01"),("blk","01","(c + 8)"),("lit","0"+nextunit)]
        target=(2,1)
    else:
        segs=[("lit","01"*c+"0"+nextunit)]
        target=(0,2*c+1)
    t=g.Tape(segs,0,0,st)
    g.WATCH[0]=lambda tp: tp.si==target[0] and tp.off==target[1] and tp.state in (1,3)
    try:
        ev,used=g.run(t,lambda tp,k:False,max_steps=20000,allow_peel=True)
    except Exception as e: return ("ERR",str(e)[:70])
    e=ev[-1]
    return (e[0],fmt(e[1][0]),e[1][1:])
for st in (1,3):
    for c in ["sym"]+list(range(1,9)):
        print("ABCDEF"[st],c,unit(c,st))
