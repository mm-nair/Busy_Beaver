from rules10 import *
v0=lin_var(0)
X=lin_add(L(2),lin_scale(3,v0))
lhsM=(C,True,(blk((0,),2),run1(X),blk((0,1,1),1),blk((0,),1)),(blk((0,),6),))
rhsM=(C,True,(blk((0,),2),run1(lin_add(X,L(7)))),(blk((0,),3),))
def pfM(d):
    def plain_until(stop,maxit=5000):
        for it in range(maxit):
            if stop(d.c): return
            d.tick()
        raise Fail('maxit')
    plain_until(lambda c: c[0]==F and c[1] and len(c[3])>0 and c[3][0][0]==(1,1,0) and not lin_isconst(c[3][0][1],1))
    d.rwL(0,'merge'); d.rwL(0,'merge')
    d.rwL(2,'zins',(1,))
    d.rwR(1,'pack',3); d.rwR(0,'merge'); d.rwR(1,'pack',3); d.rwR(0,'merge')
    d.app(r2i,[L(0),lin_add(v0,L(1))])
    def isR(c):
        q,dr,Ls,Rs=c
        return q==C and dr and len(Ls)>=2 and Ls[0]==S1(0) and Ls[1]==S1(0) and Rs==(blk((0,),3),)
    plain_until(isR)
    print('end',sc_str(d.c))
    d.rwL(0,'merge')
    while len(d.c[2])>=3 and d.c[2][1][0]==(1,) and d.c[2][2][0]==(1,): d.rwL(1,'merge')
rM=rb.prove(lhsM,rhsM,True,False,pfM)
print('rule',rM,'ok')
