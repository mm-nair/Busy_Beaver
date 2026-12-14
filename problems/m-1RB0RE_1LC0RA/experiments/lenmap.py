import sys,random,re
sys.path.insert(0,'.')
from hubstep import next_hub
random.seed(int(sys.argv[1]))
for t in range(int(sys.argv[2])):
    n=random.randint(1,4); sizes=[random.randint(1,10) for _ in range(n)]
    J="1".join("01"*a for a in sizes)+"00"
    y=int(sys.argv[3]); x=int(sys.argv[4])
    r=next_hub(x,y,J)
    s=r[2]; m=re.match(r"^((10)*)(.*)$",s)
    before="10"*x+"1"*y+J.rstrip("0")
    after=s
    print(sizes,"x",x,"x'",len(m.group(1))//2,"len before",len(before),"after",len(after.rstrip('0')), "diff",len(after.rstrip('0'))-len(before))
