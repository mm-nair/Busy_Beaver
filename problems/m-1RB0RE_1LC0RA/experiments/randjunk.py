import sys,re,random,collections
sys.path.insert(0,'.')
from junkfamily import rule
from rle import comp
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); RUNS=int(sys.argv[3])
shapes=collections.Counter(); first={}
maxlen=0
for run in range(RUNS):
    J=""
    for i in range(N):
        r=random.randrange(3)
        d=rule(r,J)
        if d is None: print("rule fail",comp(J)); break
        J=d[2]
        if len(J)>200: print("junk long",comp(J)); break
        sh=re.sub(r"\^\d+","^*",comp(J)) if J else "-"
        shapes[sh]+=1; maxlen=max(maxlen,len(J))
        if sh not in first: first[sh]=(run,i,comp(J))
print("distinct shapes",len(shapes),"maxlen",maxlen)
for s,c in shapes.most_common(): print(c,s,first[s])
