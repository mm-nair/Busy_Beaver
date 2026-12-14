import csv,sys
S=sys.argv[1]
hold=set(l.strip() for l in open(S+"/data/BB6_holdouts_515.txt") if l.strip())
accel={}
for l in open(S+"/accel.txt"):
    d,n=l.split(); accel[n.replace("HHH","---")]=d.rstrip("/")
rows=list(csv.reader(open(S+"/data/sheet.csv")))
from collections import Counter
c=Counter(); out=[]
for r in rows[1:]:
    tm=r[0].strip()
    if tm in hold:
        c[r[2]]+=1
        out.append((r[2],tm,accel.get(tm,"-"),r[1],r[3].replace("\n"," ")[:220]))
print(len(out),c)
for o in sorted(out): print(" | ".join(o))
