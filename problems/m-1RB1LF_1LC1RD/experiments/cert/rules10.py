from drive import *
TM='1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC'
A,B,C,D,E,F=range(6)
def S1(x): return ((x,),L(1))
def run1(e): return ((1,),e if isinstance(e,tuple) and len(e)==2 and isinstance(e[1],tuple) else L(e))
def blk(b,e): return (tuple(b),e if isinstance(e,tuple) and len(e)==2 and isinstance(e[1],tuple) else L(e))
eng=Engine(TM,dflt=True)
eng_nd=Engine(TM,dflt=False)
rb=RuleBook(eng_nd)
v0,v1,v2,v3,v4=[lin_var(i) for i in range(5)]
def P(c,k): return lin_add(c,L(k))
lhs=(F,True,(run1(3),S1(0),run1(v0)),(blk((1,1,0),P(v1,2)),))
rhs=(F,True,(run1(3),S1(0),run1(P(v0,3))),(blk((1,1,0),P(v1,1)),))
def pf(d):
    d.cstep(15); d.canon()
r2=rb.prove(lhs,rhs,True,False,pf)
S=(F,True,(run1(3),S1(0),run1(v0)),(blk((1,1,0),P(v1,1)),))
r2i=rb.iterate(r2,S,1,[3,0])
