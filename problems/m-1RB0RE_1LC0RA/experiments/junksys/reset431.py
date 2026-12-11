import sys,re
sys.path.insert(0,'.')
from rle import comp
M='1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
def parse(s):
    T={}
    for i,grp in enumerate(s.split("_")):
        for b in range(2):
            t=grp[3*b:3*b+3]
            T[(i,b)]=None if t[2] in "-H" else (int(t[0]),1 if t[1]=="R" else -1,ord(t[2])-65)
    return T
T=parse(M)
def step_to_next_cycle(Y,J,maxsteps=10**8):
    tape=[0]+[1,0]*6+[1]*Y+[int(c) for c in J]
    off=0; pos=0; st=0; lo=0; n=0; seen_first=False
    tape=dict(enumerate(tape)); hi=max(tape)
    while n<maxsteps:
        tr=T[(st,tape.get(pos,0))]
        if tr is None: return ("HALT",n)
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns; n+=1
        if pos>hi: hi=pos
        if pos<lo:
            lo=pos
            if st==0:
                s="".join(str(tape.get(p,0)) for p in range(lo+1,hi+1))
                m=re.match(r"^10(1+)(.*)$",s)
                if m and not s.startswith("1010"):
                    rest=m.group(2).rstrip("0")
                    return ("CYCLE",len(m.group(1))-3,rest,n)
    return ("TIMEOUT",n)
if __name__=="__main__":
    for arg in sys.argv[1:]:
        Y,J=arg.split(":") if ":" in arg else (arg,"")
        r=step_to_next_cycle(int(Y),J)
        print(Y,J or "-", "->", r[0], r[1], comp(r[2]) if len(r)>2 and r[2] else "")
