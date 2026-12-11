import sys,itertools
sys.path.insert(0,'.')
from ctlclose import build, closure, window
def skel_dfa(tab,start,k):
    def f(st,a):
        if st is None: return (start,'')
        if st=='X': return 'X'
        s,w=st
        if w=='' and (s,a) in tab: return (tab[(s,a)],'')
        w2=w+str(a)
        if len(w2)>k: return 'X'
        return (s,w2)
    return f
SK={
 '10':({('z',0):'z',('z',1):'a',('a',0):'b',('b',1):'a'},'z'),
 '10or01':({('z',0):'z',('z',1):'a',('a',0):'b',('b',1):'a',('b',0):'c',('c',1):'d',('d',0):'c'},'z'),
 '1s':({('z',0):'z',('z',1):'o',('o',1):'o'},'z'),
 'any':({('z',0):'z',('z',1):'z'},'z'),
 '01s':({('z',0):'z',('z',1):'o',('o',1):'o',('o',0):'p',('p',1):'q',('q',0):'p'},'z'),
}
if __name__=="__main__":
    for ln in SK:
      for rn in SK:
        for kL in (2,4,6,8):
          for kR in (2,4,6,8):
            dL,nL,_=build(skel_dfa(*SK[ln],kL)); dR,nR,_=build(skel_dfa(*SK[rn],kR))
            res=closure(dL,nL,dR,nR,LIM=2000000)
            if res[0]!="HALT": print(ln,rn,kL,kR,res[:2],nL,nR,flush=True)
    print("done")
