import sys
from collections import deque
TM=sys.argv[1]; K=int(sys.argv[2]); LIM=int(sys.argv[3]); MAXTOK=int(sys.argv[4])
T={}
for i,g in enumerate(TM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2] in '-H' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
WORDS=[(1,0),(0,1),(1,),(0,1,0),(1,0,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1),(1,1),(0,)]
def chain(st,word,d):
    c=list(word); n=len(c); pos=0 if d==1 else n-1; s=st; k=0
    while 0<=pos<n:
        tr=T[(s,c[pos])]
        if tr is None: return None
        w,dd,ns=tr; c[pos]=w; pos+=dd; s=ns; k+=1
        if k>100: return None
    if ((pos>=n and d==1) or (pos<0 and d==-1)) and s==st: return tuple(c)
    return None
def normalize(toks,head):
    flat=[]
    hidx=None
    for i,t in enumerate(toks):
        if i==head: hidx=len(flat)
        flat.append(t)
    out=[]; i=0; nh=None
    while i<len(flat):
        if i==hidx: nh=len(out); out.append(flat[i]); i+=1; continue
        t=flat[i]
        if t[0] in ('c','b'):
            best=None
            for w in WORDS:
                L=len(w); j=i; cnt=0; ok=True
                while j<len(flat) and j!=hidx:
                    tj=flat[j]
                    if tj[0]=='b' and tj[1]==w: cnt+=tj[2]; j+=1; continue
                    if tj[0]=='c' and j+L<=len(flat) and all(flat[j+q][0]=='c' and flat[j+q][1]==w[q] and j+q!=hidx for q in range(L)):
                        cnt+=1; j+=L; continue
                    break
                span=j-i
                hasblk=any(flat[q][0]=='b' for q in range(i,j))
                if (cnt>=K or hasblk) and span>0:
                    score=sum((len(flat[q][1])*flat[q][2]) if flat[q][0]=='b' else 1 for q in range(i,j))
                    if best is None or score>best[0]: best=(score,w,cnt,j)
            if best and best[2]>=1:
                out.append(('b',best[1],min(best[2],K))); i=best[3]; continue
        out.append(t); i+=1
    return tuple(out),nh
def place(toks,idx,st,d):
    t=toks[idx]
    if t[0]=='c': return [(toks,idx,st)]
    if t[0]=='L': return [(toks[:idx+1]+[('c',0)]+toks[idx+1:],idx+1,st)]
    if t[0]=='U': return [(toks[:idx]+[('c',b)]+toks[idx:],idx,st,'F') for b in (0,1)]
    word,k=t[1],t[2]
    ch=chain(st,word,d)
    if ch is not None:
        toks2=toks[:idx]+[('b',ch,k)]+toks[idx+1:]
        return place(toks2,idx+d,st,d)
    outs=[]
    if k==0:
        toks0=toks[:idx]+toks[idx+1:]
        outs+=place(toks0,idx if d==1 else idx-1,st,d)
    k1=max(k,1)-1
    cells=[('c',x) for x in word]
    if d==1: outs.append((toks[:idx]+cells+[('b',word,k1)]+toks[idx+1:],idx,st))
    else: outs.append((toks[:idx]+[('b',word,k1)]+cells+toks[idx+1:],idx+len(cells),st))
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
            add((res[0],res[1],res[2]),key)
    return ("CLOSED",len(seen),None,par)
def show(c):
    toks,h,st=c
    return ' '.join(('['+'ABCDEF'[st]+':' if i==h else '')+({'L':'|','U':'U'}.get(t[0]) or (str(t[1]) if t[0]=='c' else '('+''.join(map(str,t[1]))+')^'+str(t[2])+'+'))+(']' if i==h else '') for i,t in enumerate(toks))
start=([('L',),('c',0),('c',1),('c',0),('U',)],1,0)
r=explore(start)
print(r[0],r[1])
if r[2]:
    k=r[2]; chainl=[]
    while k is not None and len(chainl)<40: chainl.append(k); k=r[3][k]
    for c in reversed(chainl): print(show(c))
