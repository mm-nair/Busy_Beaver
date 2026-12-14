import pickle,sys,re,collections
sys.path.insert(0,'.')
from rle import comp
seen,edges=pickle.load(open('junkbfs.pkl','rb'))
def sh(j): return re.sub(r"\^\d+","^*",comp(j)) if j else '-'
g=collections.defaultdict(collections.Counter)
for j,es in edges.items():
    for e in es:
        g[(sh(j),e[0])][sh(e[1]) if e[1] is not None else 'FAIL']+=1
for k in sorted(g): print(k[0],'| r',k[1],'->',dict(g[k]))
