import sys,random,re
sys.path.insert(0,'.')
from hubstep import next_hub
from rle import comp
random.seed(int(sys.argv[1]))
for t in range(int(sys.argv[2])):
    n=random.randint(1,4); sizes=[random.randint(1,10) for _ in range(n)]
    J="1".join("01"*a for a in sizes)+"00"
    y=int(sys.argv[3]); x=20
    r=next_hub(x,y,"0"+J[1:] if False else J)
    if r[0]!="A": print(sizes,r); continue
    s=r[2]; m=re.match(r"^((10)*)(1*)(.*)$",s)
    print(sizes,"-> x'",len(m.group(1))//2,"y'",len(m.group(3)),"junk",comp(m.group(4)))
