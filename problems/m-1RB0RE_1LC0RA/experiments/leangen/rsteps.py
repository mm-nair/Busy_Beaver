import sys; sys.path.insert(0,'.')
import gen431b as g
g.LEFT[0]='l'; g.RIGHT[0]='r'
SEP="1010100"
ST={'C':2,'E':4,'B':1}
def mk(leftlit,chunks):
    segs=[("lit",leftlit)]
    for n in chunks:
        segs.append(("lit",SEP+("10"*n if isinstance(n,int) else "")))
        if not isinstance(n,int): segs.append(("blk","10",n))
    out=[]
    for x in segs:
        if x[0]=="lit" and out and out[-1][0]=="lit": out[-1]=("lit",out[-1][1]+x[1])
        else: out.append(x)
    out.append(("lit",SEP))
    return out
def step(cin,leftlit,chunks,cout):
    segs=mk(leftlit,chunks)
    t=g.Tape(segs,0,len(leftlit),ST[cin])
    def w(t): return t.si==len(t.segs)-1 and t.off==0 and t.state==ST[cout]
    g.WATCH[0]=w
    try:
        ev,used=g.run(t,lambda t,k:False,max_steps=50000,allow_peel=True)
        return ev,used
    except Exception as e: return str(e)[:100]
def show(r):
    if isinstance(r,str): return "FAIL "+r
    ev,used=r
    return "OK "+g.render(ev[-1][1],ev[-1][2]).replace('([1, 0] : List (Fin 2))','P').replace(' : List (Fin 2))',')')
if __name__=="__main__":
    L="1"
    for n,cout in ((3,'C'),(4,'E'),("(n + 5)",'C'),(5,'C'),(6,'C')):
        print("C",n,cout,show(step('C',L,[n],cout)))
