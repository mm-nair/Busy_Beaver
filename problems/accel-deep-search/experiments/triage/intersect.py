import sys
S=sys.argv[1]
hold=set(l.strip() for l in open(S+"/data/BB6_holdouts_515.txt") if l.strip())
hits=[]
for l in open(S+"/accel.txt"):
    d,n=l.split()
    tm=n.replace("HHH","---")
    if tm in hold: hits.append((d,tm))
print(len(hits))
from collections import Counter
print(Counter(d for d,_ in hits))
open(S+"/hits.txt","w").write("\n".join(f"{d} {t}" for d,t in hits)+"\n")
