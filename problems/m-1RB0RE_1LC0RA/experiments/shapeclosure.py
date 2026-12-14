import sys,re,collections,itertools
sys.path.insert(0,'.')
from junkfamily import rule
from rle import comp
def shape_of(J):
    return re.sub(r"\^\d+","^*",comp(J)) if J else "-"
def tokens(J):
    return comp(J) if J else ""
def instances(shape,vals):
    if shape=="-": yield ""; return
    parts=shape.split()
    blocks=[]
    for p in parts:
        m=re.fullmatch(r"\((\w+)\)\^\*",p)
        blocks.append(("blk",m.group(1)) if m else ("lit",p))
    nb=sum(1 for b in blocks if b[0]=="blk")
    for combo in itertools.product(vals,repeat=nb):
        it=iter(combo); out=""
        for b in blocks: out+= b[1]*next(it) if b[0]=="blk" else b[1]
        yield out
seen={"-":0}; todo=["-"]; MAX=int(sys.argv[1]); vals=[int(v) for v in sys.argv[2].split(",")]
edges=collections.defaultdict(set)
while todo and len(seen)<MAX:
    sh=todo.pop(0)
    for J in instances(sh,vals):
        if len(J)>90: continue
        for r in range(3):
            d=rule(r,J)
            if d is None: edges[sh].add("FAIL"); continue
            s2=shape_of(d[2]); edges[sh].add(s2)
            if s2 not in seen: seen[s2]=len(seen); todo.append(s2)
print("shapes",len(seen),"open",len(todo))
for s in seen: print(s,"->",sorted(edges[s])[:8])
