from rules10 import *
v0=lin_var(0)
X=lin_add(L(2),lin_scale(3,v0))
lhsA=(C,True,(blk((0,),2),run1(X),blk((0,1,1),2)),(blk((0,),6),))
rhsA=(C,True,(blk((0,),2),run1(lin_add(X,L(9)))),(blk((0,),3),))
def pfA(d):
    def plain_until(stop,maxit=5000):
        for it in range(maxit):
            if stop(d.c): return
            d.tick()
        raise Fail('maxit')
    plain_until(lambda c: c[0]==F and c[1] and len(c[3])>0 and c[3][0][0]==(1,1,0) and not lin_isconst(c[3][0][1],1))
    d.expose(True,3)
    d.rwL(0,'merge'); d.rwL(0,'merge'); d.rwL(2,'merge')
    d.rwR(1,'pack',3); d.rwR(0,'merge'); d.rwR(1,'pack',3); d.rwR(0,'merge')
    d.app(r2i,[L(2),lin_add(v0,L(1))])
    def isR(c):
        q,dr,Ls,Rs=c
        return q==C and dr and len(Ls)>=2 and Ls[0]==S1(0) and Ls[1]==S1(0) and Rs==(blk((0,),3),)
    plain_until(isR)
    d.rwL(0,'merge')
    for _ in range(6): d.rwL(1,'merge')
    d.rwL(2,'zdrop')
rA=rb.prove(lhsA,rhsA,True,False,pfA)
def rdef_lean(rd):
    if rd[0]=='prove':
        lhs,rhs,plus,dflt=rd[1]
        return '.prove ⟨%s, %s, %s, %s⟩\n    [%s]'%(sc_lean(lhs),sc_lean(rhs),'true' if plus else 'false','true' if dflt else 'false',', '.join(rd[2]))
    _,j,S,k,ds=rd
    return '.iter %d %s %d [%s]'%(j,sc_lean(S),k,', '.join(map(str,ds)))
def rule_lean(r):
    lhs,rhs,plus,dflt=r
    return '⟨%s, %s, %s, %s⟩'%(sc_lean(lhs),sc_lean(rhs),'true' if plus else 'false','true' if dflt else 'false')
out=[]
out.append('def absorbRDefs : List Cert.RDef := [\n  '+',\n  '.join(rdef_lean(rd) for rd in rb.rdefs)+']')
out.append('def absorbRules : List Cert.Rule := [\n  '+',\n  '.join(rule_lean(r) for r in rb.rules)+']')
out.append('def absorbRule : Cert.Rule := '+rule_lean(rb.rules[rA]))
open('absorb_lean.txt','w').write('\n\n'.join(out)+'\n')
print(len(rb.rdefs),'rdefs; rule index',rA, 'script len',len(rb.rdefs[rA][2]))
