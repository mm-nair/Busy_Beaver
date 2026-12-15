import sys
def parse(s):
    t={}
    for q,part in enumerate(s.split('_')):
        for b in range(2):
            w,d,n=part[3*b],part[3*b+1],part[3*b+2]
            t[(q,b)]=None if w=='-' else (int(w),1 if d=='R' else -1,ord(n)-65)
    return t
def run(s,steps,cb=None):
    t=parse(s);tape={};pos=0;st=0;n=0
    while n<steps:
        b=tape.get(pos,0);x=t[(st,b)]
        if x is None: return ('HALT',n,tape,pos,st)
        tape[pos]=x[0];pos+=x[1];st=x[2];n+=1
        if cb: cb(n,tape,pos,st)
    return ('RUN',n,tape,pos,st)
def show(tape,pos,st,pad=0):
    lo=min(list(tape)+[pos]);hi=max(list(tape)+[pos])
    s=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
    p=pos-lo
    return s[:p]+'['+chr(65+st)+']'+s[p:] if True else s
if __name__=='__main__':
    m=sys.argv[1];N=int(sys.argv[2])
    def cb(n,tape,pos,st):
        if n<=N: print(n,show(tape,pos,st))
    run(m,N,cb)
