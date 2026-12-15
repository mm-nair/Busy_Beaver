import sys
def parse(s):
    rows=s.split('_'); T={}
    for i,r in enumerate(rows):
        for b in range(2):
            t=r[3*b:3*b+3]
            if t[2]=='-' : T[(i,b)]=None
            else: T[(i,b)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
def run(s,steps,show_every=None,show_states=None):
    T=parse(s); tape={}; pos=0; st=0
    for n in range(steps):
        b=tape.get(pos,0); tr=T[(st,b)]
        if tr is None: return ('HALT',n,st,b)
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns
        if show_states and st in show_states and ...: pass
    return ('RUN',steps,tape,pos,st)
def fmt(tape,pos,st):
    if not tape: return ''
    lo=min(min(tape),pos); hi=max(max(tape),pos)
    out=[]
    for i in range(lo,hi+1):
        c=str(tape.get(i,0))
        if i==pos: out.append('['+'ABCDEF'[st]+c+']')
        else: out.append(c)
    return ''.join(out)
if __name__=='__main__':
    s=sys.argv[1]; N=int(sys.argv[2])
    T=parse(s); tape={}; pos=0; st=0
    for n in range(N):
        b=tape.get(pos,0); tr=T[(st,b)]
        if tr is None: print('HALT',n); break
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns
        if n%int(sys.argv[3])==0: print(n,fmt(tape,pos,st))
