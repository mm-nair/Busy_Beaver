import sys
sys.path.insert(0,'.')
import gen431b as g
from dtree431 import stop
g.LEFT[0]="default"
def attempt(segs,label):
    t=g.Tape(segs,len(segs)-1,0,0)
    try:
        ev,used=g.run(t,stop,max_steps=100000,allow_peel=True)
        print(label,"OK ->",g.render(ev[-1][1],ev[-1][2]))
        return ev,used
    except Exception as e:
        print(label,"FAIL",type(e).__name__,str(e)[:150]); return None
if __name__=="__main__":
    B,A,X=map(int,sys.argv[1:4])
    attempt([("lit","0"),("blk","1","(b + %d)"%B),("lit","1"),("blk","01","(a + %d)"%A),("lit","011"),("blk","01","(x + %d)"%X),("lit","0")],"y2 (01)^a 1^b")
