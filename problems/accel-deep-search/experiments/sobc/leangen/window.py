from sobcgen import *
from tick import stop_after
def digit(a,b,c,d): return "1%d111%d1%d111%d"%(a,b,c,d)
def low(a,v):
    bc=(v-2)%4
    return "1%d111%d1%d1110"%(a,bc>>1,bc&1)
def try_tick(full, word="010111", post="", recs=12):
    for wlen in range(1,len(full)+1):
        win=full[-wlen:]
        t=Tape([("lit",win),("blk",word,"k"),("lit",post+"0")],2,len(post),STATES.index("B"))
        try:
            ev,used=run(t,stop_after(recs))
            return wlen, ev
        except RuntimeError as e:
            if "fell" in str(e): continue
            raise
    return None, None
if __name__=="__main__":
    upper=digit(1,0,1,1)
    for a in (0,1):
        for v in range(4):
            full="111110"*2+"1110"+digit(1,1,1,1-a)+low(a,v)+"1111111"
            w,ev=try_tick(full)
            end=ev[-1][1][0] if ev else None
            print("a",a,"v",v,"window",w,"end",end)
