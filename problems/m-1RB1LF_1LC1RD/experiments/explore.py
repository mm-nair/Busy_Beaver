import sys
from sim import parse
M10='1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC'
T=parse(M10)
def build(runs):
    cells=[]
    for i,r in enumerate(runs):
        if i: cells.append(0)
        cells+= [1]*r
    return cells
def runlist(tape,lo,hi):
    out=[];run=0
    for i in range(lo,hi+1):
        if tape.get(i,0): run+=1
        else: out.append(run); run=0
    out.append(run)
    return out
def canon(tape,pos,st):
    if st!=2: return None
    ks=[k for k,v in tape.items() if v]
    if not ks: return None
    lo=min(ks); hi=max(ks)
    if hi==pos-3 and tape.get(pos,0)==0:
        return ('R',tuple(runlist(tape,lo,hi)))
    if lo==pos+2 and tape.get(pos,0)==0 and tape.get(pos+1,0)==0:
        return ('L',tuple(runlist(tape,lo,hi)))
    return None
def step_from(kind,runs,maxsteps=10**7):
    cells=build(runs)
    tape={i:c for i,c in enumerate(cells) if c}
    if kind=='R': pos=len(cells)+2
    else: pos=-2
    st=2; n=0
    while n<maxsteps:
        b=tape.get(pos,0); tr=T[(st,b)]
        if tr is None: return ('HALT',n)
        w,d,ns=tr
        if w: tape[pos]=1
        else: tape.pop(pos,None)
        pos+=d; st=ns; n+=1
        c=canon(tape,pos,st) if st==2 else None
        if c: return (c,n)
    return ('TIMEOUT',n)
if __name__=='__main__':
    kind=sys.argv[1]; runs=list(map(int,sys.argv[2:]))
    print(step_from(kind,runs))
