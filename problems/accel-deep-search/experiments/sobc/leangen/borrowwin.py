from checkdec import encode, word_of
from window import try_tick
import itertools
res={}
for ds in itertools.product(range(8),repeat=4):
    ds=list(ds)
    for low in range(4):
        reg=encode(ds,low)
        V=((ds[0]*8+ds[1])*8+ds[2])*8+ds[3]
        if V*4+low==0: continue
        full="111110"*3+reg
        w,ev=try_tick(full)
        nz=0
        if low==0:
            j=3
            while ds[j]==0: j-=1
            depth_digits=3-j
            u=ds[j]
            extra=w-19-12*depth_digits
            key=("borrow",u)
            res.setdefault(key,set()).add(extra)
        else:
            res.setdefault(("low",low),set()).add(w)
for k,v in sorted(res.items()): print(k,sorted(v))
