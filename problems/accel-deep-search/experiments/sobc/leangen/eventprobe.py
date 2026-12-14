import sys
sys.path.insert(0,"..")
from sobcgen import *
from tickgen import stop_after, WALL, TAIL
from counterdigits import decode
P="0".join("1"*x for x in [1,11,3,1,3,1,1,5,3,7,3,7])+"0"
def chunk(v):
    x=(v+4)%8; b,c,d=x>>2,(x>>1)&1,x&1
    return "111%d1%d111%d1%d"%(b,c,d,1-d)
def lowchunk(v):
    bc=(v-2)%4
    return "111%d1%d1110"%(bc>>1,bc&1)
def enc(ds,low): return "111011"+"".join(chunk(v) for v in ds)+lowchunk(low)+TAIL
for m in (1,2,3,4):
    for n in (2,3,4,6):
        full=P+"111110"*n+enc([0]*(m-1),0)
        for recs in (12,):
            for w in range(1,len(full)+1):
                t=Tape([("lit",full[-w:]),("blk",WALL,"k"),("lit","0")],2,0,STATES.index("B"))
                try:
                    ev,used=run(t,stop_after(recs)); break
                except RuntimeError as e:
                    if "fell" in str(e): continue
                    raise
            segs=ev[-1][1][0]
            newfull=full[:len(full)-w]+segs[0][1]
            body=newfull[len(P):]
            nf=0
            while body.startswith("111110"): body=body[6:]; nf+=1
            print("m",m,"n",n,"window",w,"post",segs[2][1],"fuel after",nf,"rest",body, decode(body if body.startswith("1110") else "x"))
