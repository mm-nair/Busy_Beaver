import sys, time
sys.set_int_max_str_digits(0)
from t377 import step
def fast(a,b,c):
    if a>=2 and b>=3:
        k=a//2
        return (a-2*k,b+3*k,c)
    return step(a,b,c)
s=(0,0,1); n=0; t0=time.time(); eras=0
while True:
    if s[0]==0 and s[1]==0:
        eras+=1
        print("era",eras,"start C bits",s[2].bit_length(), "C" if s[2]<10**6 else "", s[2] if s[2]<10**6 else "", "steps",n,"t",round(time.time()-t0,1),flush=True)
    s2=fast(*s)
    n+=1
    if s2 is None:
        print("HALT at macro",n,"b bits",s[1].bit_length(),flush=True); break
    s=s2
    if n%2000000==0: print(" ..n",n,"c",s[2] if s[2]<10**12 else s[2].bit_length(),"bbits",s[1].bit_length(),flush=True)
