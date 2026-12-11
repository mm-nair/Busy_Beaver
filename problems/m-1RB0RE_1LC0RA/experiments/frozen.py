import sys
sys.path.insert(0,'.')
import pdsR
from ctlclose import build, window, prod
def frozen(m):
    def f(st,a):
        if st is None: return ('Z',0)
        ph,c=st
        if ph=='Z': return ('Z',0) if a==0 else ('R',1%m)
        if ph=='R': return ('R',(c+1)%m) if a==1 else ('A0',c)
        if ph=='A0': return ('A1',c) if a==1 else ('X',0)
        if ph=='A1': return ('A0',c) if a==0 else ('B',c)
        if ph=='B': return ('X',0)
        return ('X',0)
    return f
if __name__=="__main__":
    for m in (1,3):
        for kR in range(0,8):
            dR,nR,_=build(prod(window(kR),frozen(m)))
            print(m,kR,nR,pdsR.poststar(dR,nR),flush=True)
