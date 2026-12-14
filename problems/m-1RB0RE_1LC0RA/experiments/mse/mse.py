import sys
from collections import deque
TM=sys.argv[1] if len(sys.argv)>1 else '1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---'
T={}
for i,g in enumerate(TM.split('_')):
    for b in range(2):
        t=g[3*b:3*b+3]; T[(i,b)]=None if t[2] in '-H' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
K=int(sys.argv[2]) if len(sys.argv)>2 else 3
WORDS=[(1,0),(0,1),(1,1),(1,),(0,),(1,1,0),(0,1,1),(1,0,1)]
def chain(st,word,d):
    c=list(word); n=len(c); pos=0 if d==1 else n-1; s=st; k=0
    while 0<=pos<n:
        tr=T[(s,c[pos])]
        if tr is None: return None
        w,dd,ns=tr; c[pos]=w; pos+=dd; s=ns; k+=1
        if k>200: return None
    if (pos>=n and d==1) or (pos<0 and d==-1):
        if s==st: return tuple(c)
    return None
def compress(items,head):
    out=[]; i=0; nh=None
    while i<len(items):
        if i==head: nh=len(out); out.append(items[i]); i+=1; continue
        it=items[i]
        if it[0]=='c':
            best=None
            for w in WORDS:
                L=len(w); r=0; j=i
                while j+L<=len(items) and all(items[j+t][0]=='c' and items[j+t][1]==w[t] and j+t!=head for t in range(L)):
                    r+=1; j+=L
                if r>=2*K and (best is None or r*L>best[0]): best=(r*L,w,r)
            if best:
                out.append(('b',best[1],min(best[2],K))); i+=best[0]; continue
        out.append(it); i+=1
    merged=[]; 
    for idx,it in enumerate(out):
        if merged and it[0]=='b' and merged[-1][0]=='b' and merged[-1][1]==it[1] and idx!=nh and len(merged)-1!=nh_map(merged,nh,idx):
            pass
        merged.append(it)
    return tuple(out),nh
def nh_map(m,nh,idx): return -1
def canon(shape):
    items,head,st=shape
    items=list(items)
    for idx,it in enumerate(items):
        if it[0]=='b': items[idx]=('b',it[1],min(it[2],K))
    return (tuple(items),head,st)
def successors(shape):
    items,head,st=shape
    items=list(items)
    cell=items[head]
    tr=T[(st,cell[1])]
    if tr is None: return "HALT"
    w,d,ns=tr
    items[head]=('c',w)
    nhd=head+d
    res=[]
    def place(items,nhd,ns,d):
        it=items[nhd]
        if it[0]=='c': return [(tuple(items),nhd,ns)]
        if it[0]=='L':
            items=items[:nhd+1]+[('c',0)]+items[nhd+1:]
            return [(tuple(items),nhd+1,ns)]
        if it[0]=='T':
            out=[]
            for b in (0,1):
                it2=items[:nhd]+[('c',b)]+items[nhd:]
                out.append((tuple(it2),nhd,ns))
            return out
        if it[0]=='b':
            word,lb=it[1],it[2]
            ch=chain(ns,word,d)
            if ch is not None:
                items2=items[:nhd]+[('b',ch,lb)]+items[nhd+1:]
                return place(items2,nhd+d,ns,d)
            outs=[]
            if lb==0:
                items0=items[:nhd]+items[nhd+1:]
                outs+=place(items0,nhd if d==1 else nhd-1,ns,d)
            lb2=max(lb,1)
            cells=[('c',x) for x in word]
            if d==1:
                items1=items[:nhd]+cells+[('b',word,lb2-1)]+items[nhd+1:]
                outs.append((tuple(items1),nhd,ns))
            else:
                items1=items[:nhd]+[('b',word,lb2-1)]+cells+items[nhd+1:]
                outs.append((tuple(items1),nhd+len(cells),ns))
            return outs
        raise Exception("bad")
    return place(items,nhd,ns,d)
def normalize(shape):
    items,head,st=shape
    items,head=compress(list(items),head)
    return canon((items,head,st))
start=((('L',),('c',0),('c',1),('c',0),('T',)),1,0)
seen={normalize(start)}; dq=deque([normalize(start)])
LIM=int(sys.argv[3]) if len(sys.argv)>3 else 200000
MAXLEN=int(sys.argv[4]) if len(sys.argv)>4 else 40
halt=None
while dq:
    sh=dq.popleft()
    if len(sh[0])>MAXLEN: continue
    s=successors(sh)
    if s=="HALT": halt=sh; break
    for s2 in s:
        n2=normalize(s2)
        if n2 not in seen:
            seen.add(n2); dq.append(n2)
            if len(seen)>LIM: print("LIMIT",len(seen)); sys.exit()
def show(sh):
    items,head,st=sh
    out=[]
    for i,it in enumerate(items):
        s={'L':'|','T':'W..'}.get(it[0]) or (str(it[1]) if it[0]=='c' else '('+''.join(map(str,it[1]))+')^%d+'%it[2])
        if i==head: s='['+'ABCDEF'[st]+s+']'
        out.append(s)
    return ' '.join(out)
print("shapes",len(seen),"HALT" if halt else "CLOSED-or-cut")
if halt: print(show(halt))
