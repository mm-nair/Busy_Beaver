import sys
sys.path.insert(0,'.')
from b2try import *
def build2(a,k,kind):
    if kind=="ones":
        s=[("lit","0")]+([("blk","1","(k + 7)"),("lit","")] if k=="sym" else [("lit","1"*k)])+[("lit","0011")]
    else:
        s=[("lit","00011")]
    s+= [("blk","01","(a + 8)"),("lit","")] if a=="sym" else [("lit","01"*a)]
    s+=[("lit","011"),("blk","01","(x + 8)"),("lit","0")]
    return norm(s)
for a in ["sym",0,1,2,3,5,7]:
    for kind,ks in (("ones",["sym",1,2,3,4,5,6]),("zz",[None])):
        for k in ks:
            segs=build2(a,k,kind)
            t=g.Tape(segs,len(segs)-1,0,0)
            try:
                ev,used=g.run(t,stop,max_steps=400000,allow_peel=True); print(a,kind,k,"ok")
            except Exception as e: print(a,kind,k,"FAIL",str(e)[:70])
