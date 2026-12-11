import sys; sys.path.insert(0,'.')
import gen431b as g
g.LEFT[0]='l'; g.RIGHT[0]='r'
L17=[1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,1]
D17=''.join(map(str,L17[::-1]))
def run(n, nexts, startseg=2):
    segs=[("lit",D17),("blk","11","(p + 2)"),("lit","1010100"+"10"*n)]+nexts
    t=g.Tape(segs,2,0,2)
    nsegs=len(segs)
    g.WATCH[0]=lambda t: t.state==2 and t.si>=3 and t.segs[t.si][0]=='lit' and g.text(t.segs[t.si][1][t.off:t.off+7])=='1010100'
    try:
        ev,used=g.run(t,lambda t,k: False,max_steps=20000,allow_peel=True)
    except Exception as e:
        return "ERR "+str(e)[:80]
    return ev
if __name__=="__main__":
    for n in (3,4,5,7,"sym"):
        nx=[("blk","10","(k + 9)"),("lit","1010100"),("blk","10","(q + 9)"),("lit","1")]
        if n=="sym":
            segs_n=None
        ev=run(n,nx) if n!="sym" else None
        if ev is None: continue
        if isinstance(ev,str): print(n,ev); continue
        print(n,[(e[0], e[4] if len(e)>4 else '') for e in ev])
        print("   END",g.render(ev[-1][1],ev[-1][2]).replace('([1, 0] : List (Fin 2))','P').replace(' : List (Fin 2))',')'))
