import sys
from collections import deque
TM=sys.argv[1]; K=int(sys.argv[2]); LIM=int(sys.argv[3]); MAXTOK=int(sys.argv[4])
WORDS=[tuple(map(int,w)) for w in sys.argv[5].split(',')] if len(sys.argv)>5 else [(1,0),(0,1),(1,),(0,),(0,1,0),(1,0,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1)]
T={}
for i,g in enumerate(TM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2] in '-H' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def chain(st,word,d):
    c=list(word); n=len(c); pos=0 if d==1 else n-1; s=st; k=0
    while 0<=pos<n:
        tr=T[(s,c[pos])]
        if tr is None: return None
        w,dd,ns=tr; c[pos]=w; pos+=dd; s=ns; k+=1
        if k>100: return None
    if ((pos>=n and d==1) or (pos<0 and d==-1)) and s==st: return tuple(c)
    return None
def normalize(toks,hidx):
    out=[]; i=0; nh=None
    while i<len(toks):
        if i==hidx: nh=len(out); out.append(toks[i]); i+=1; continue
        t=toks[i]
        if t[0] in ('c','b'):
            best=None
            for w in WORDS:
                L=len(w); j=i; cnt=0; plus=False; nb=0
                while j<len(toks) and j!=hidx:
                    tj=toks[j]
                    if tj[0]=='b' and tj[1]==w: cnt+=tj[2]; plus=plus or tj[3]; j+=1; nb+=1; continue
                    if tj[0]=='c' and j+L<=len(toks) and all(toks[j+q][0]=='c' and toks[j+q][1]==w[q] and j+q!=hidx for q in range(L)):
                        cnt+=1; j+=L; continue
                    break
                if j>i and (nb>0 or cnt>=K):
                    cover=j-i
                    if best is None or cover>best[0]: best=(cover,w,cnt,plus,j)
            if best:
                _,w,cnt,plus,j=best
                if cnt>K: cnt=K; plus=True
                out.append(('b',w,cnt,plus)); i=j; continue
        out.append(t); i+=1
    return tuple(out),nh
def place(toks,idx,st,d):
    t=toks[idx]
    if t[0]=='c': return [(toks,idx,st)]
    if t[0]=='L': return [(toks[:idx+1]+[('c',0)]+toks[idx+1:],idx+1,st)]
    if t[0]=='U': return [(toks[:idx]+[('c',b)]+toks[idx:],idx,st) for b in (0,1)]
    _,word,k,plus=t
    ch=chain(st,word,d)
    if ch is not None:
        toks2=toks[:idx]+[('b',ch,k,plus)]+toks[idx+1:]
        return place(toks2,idx+d,st,d)
    outs=[]
    rest=[]
    if k==0:
        toks0=toks[:idx]+toks[idx+1:]
        outs+=place(toks0,idx if d==1 else idx-1,st,d)
        if not plus: return outs
        k1=0
    else: k1=k-1
    cells=[('c',x) for x in word]
    blk=[('b',word,k1,plus)] if (k1>0 or plus) else []
    if d==1: outs.append((toks[:idx]+cells+blk+toks[idx+1:],idx,st))
    else: outs.append((toks[:idx]+blk+cells+toks[idx+1:],idx+len(blk)+len(cells)-1,st))
    return outs
def explore(start):
    seen={}; dq=deque(); par={}
    def add(cfg,frm):
        toks,h,st=cfg
        nt,nh=normalize(list(toks),h)
        key=(nt,nh,st)
        if key not in seen:
            seen[key]=len(seen); par[key]=frm; dq.append(key)
    add(start,None)
    while dq:
        if len(seen)>LIM: return ("LIMIT",len(seen),dq[-1],par)
        key=dq.popleft(); toks,h,st=key
        if len(toks)>MAXTOK: return ("TOOLONG",len(seen),key,par)
        tr=T[(st,toks[h][1])]
        if tr is None: return ("HALT",len(seen),key,par)
        w,d,ns=tr
        tk=list(toks); tk[h]=('c',w)
        for res in place(tk,h+d,ns,d):
            add(res,key)
    return ("CLOSED",len(seen),None,par)
def show(c):
    toks,h,st=c
    def f(t):
        if t[0]=='L': return '|'
        if t[0]=='U': return 'U'
        if t[0]=='c': return str(t[1])
        return '('+''.join(map(str,t[1]))+')^'+str(t[2])+('+' if t[3] else '')
    return ' '.join(('['+'ABCDEF'[st]+':' if i==h else '')+f(t)+(']' if i==h else '') for i,t in enumerate(toks))
start=([('L',),('c',0),('c',1),('c',0),('U',)],1,0)
r=explore(start)
print(r[0],r[1])
if r[2]:
    k=r[2]; chainl=[]
    while k is not None and len(chainl)<int(sys.argv[6] if len(sys.argv)>6 else 30): chainl.append(k); k=r[3][k]
    for c in reversed(chainl): print(show(c))
