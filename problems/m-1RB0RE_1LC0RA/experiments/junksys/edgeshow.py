import pickle,sys,re,random
sys.path.insert(0,'.')
from rle import comp
seen,edges=pickle.load(open('junkbfs.pkl','rb'))
pat=re.compile(sys.argv[1]); random.seed(1)
ks=[j for j in edges if pat.fullmatch(comp(j) if j else '-')]
random.shuffle(ks)
for j in ks[:int(sys.argv[2])]:
    print(comp(j) if j else '-')
    for e in edges[j]:
        if e[1] is None: print("   r",e[0],"FAIL"); continue
        print("   r",e[0],"slope",e[2],"c",e[3],"->",comp(e[1]) if e[1] else '-')
