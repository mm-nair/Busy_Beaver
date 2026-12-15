import sys
from sim import parse
from explore import build
T=parse('1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC')
runs=list(map(int,sys.argv[1:]))
cells=build(runs); tape={i:c for i,c in enumerate(cells)}
seps=[]; p=0
for i,r in enumerate(runs[:-1]): p+=r; seps.append(p); p+=1
pos=len(cells)+2; st=2; minpos=pos; n=0; events=[]
while n<200000:
    b=tape.get(pos,0); tr=T[(st,b)]
    if tr is None: print('HALT'); break
    w,d,ns=tr; tape[pos]=w; pos+=d; st=ns; n+=1
    if pos<minpos:
        minpos=pos
        if pos in seps or pos==-1: events.append((n,pos,'ABCDEF'[st],'sep' if pos in seps else 'leftend'))
    if pos>len(cells)+6: break
print('separators',seps)
for e in events: print(e)
