import sys
sys.path.insert(0,"..")
from counterdigits import decode
from window import *
def word_of(v,a,top=False):
    x=(v+4)%8
    return "1%d111%d1%d111%d"%(a,x>>2,(x>>1)&1,x&1)
def encode(ds,low):
    out=[];a=1
    for v in ds:
        w=word_of(v,a); out.append(w); a=1-int(w[11])
    bc=(low-2)%4
    out.append("1%d111%d1%d1110"%(a,bc>>1,bc&1))
    return "1110"+"".join(out)+"1111111"
if __name__=="__main__":
    import itertools
    if __name__=="__main__":
      pass
    bad=0
    for ds in itertools.product(range(8),repeat=3):
        for low in range(4):
            reg=encode(list(ds),low)
            V=decode(reg)
            assert V is not None and V[0]==((ds[0]*8+ds[1])*8+ds[2])*4+low, (ds,low,V)
            if V[0]==0: continue
            full="111110"*3+reg
            w,ev=try_tick(full)
            segs=ev[-1][1][0]
            newwin=segs[0][1]
            newfull=full[:len(full)-w]+newwin
            post=segs[2][1]
            V2=decode(newfull[18:])
            if V2 is None or V2[0]!=V[0]-1 or post!="0101110101110":
                bad+=1; print("BAD",ds,low,V,V2,post)
            if ds[1:]==(0,0) and low==0 or (ds[2]==0 and low==0 and ds[1]!=0) or low==0 and ds[2]!=0:
                pass
    print("bad",bad)
    for ds,low in [((5,3,1),1),((5,3,1),0),((5,3,0),0),((5,0,0),0),((1,0,0),0)]:
        full="111110"*3+encode(list(ds),low); w,ev=try_tick(full); print(ds,low,"window",w)
