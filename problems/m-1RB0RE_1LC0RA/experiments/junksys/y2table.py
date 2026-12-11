import sys,re
sys.path.insert(0,'.')
from failin_lib import hubstep
from rle import comp
def parse(W):
    i=0;x=0
    while W[i:i+2]=='10': i+=2;x+=1
    y=0
    while W[i:i+1]=='1': i+=1;y+=1
    return x,y,W[i:].rstrip('0')
seen=set()
for line in open('cases.txt'):
    if not line.startswith('HUB y=2'): continue
    Jr=line.split('J= ')[1].strip()
    if Jr in seen: continue
    seen.add(Jr)
def expand(r):
    if r=='-': return ''
    out=''
    for t in r.split():
        m=re.fullmatch(r'\((\w+)\)\^(\d+)',t)
        out+= m.group(1)*int(m.group(2)) if m else t
    return out
import collections
res=collections.defaultdict(set)
for Jr in seen:
    J=expand(Jr)
    for x in (10,11):
        W2=hubstep('10'*x+'11'+J)
        if W2 is None: print("BAD",Jr); continue
        x2,y2,J2=parse(W2)
        sh=re.sub(r'\^\d+','^*',Jr)
        res[sh].add((re.sub(r'\^\d+','^*',comp(J2)) if J2 else '-', 'x\'small' if x2<=1 else "x'big"))
for s in sorted(res): print(s,'->',sorted(res[s]))
