import sys,random
M='1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
T={}
for i,g in enumerate(M.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def hub(x,y,t):
    return [0]+[1,0]*x+[1]*y+[int(c) for c in t]
def next_hub(x,y,t,N=10**7):
    tape=dict(enumerate(hub(x,y,t))); pos=0; st=0; lo=0; steps=0
    for n in range(N):
        a=tape.get(pos,0); tr=T[(st,a)]
        if tr is None: return ("HALT",n)
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns
        if pos<lo:
            lo=pos
            if st==0 and tape.get(pos+1)==1 and tape.get(pos+2)==0:
                hi=max(tape)
                s="".join(str(tape.get(p,0)) for p in range(pos+1,hi+1)).rstrip("0")
                return ("A",n+1,s)
    return ("TIMEOUT",)
def enc(x,y,t): return ("10"*x+"1"*y+t).rstrip("0")
if __name__=="__main__":
    random.seed(1)
    bad=0
    for x in range(1,25):
        for y in range(0,12):
            for _ in range(30):
                t="0"+"".join(random.choice("01") for _ in range(random.randint(0,12)))
                r=next_hub(x,y,t)
                ok = r[0]=="A" and r[2]==enc(x+5,y-3,t) if y>=3 else None
                if y>=3 and not ok:
                    bad+=1
                    if bad<10: print("x",x,"y",y,"t",t,"->",r)
    print("violations of sweep rule (y>=3):",bad)
