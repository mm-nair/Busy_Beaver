import sys
from sim import parse
T=parse('1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC')
def run_until(cells,pos,st,target_cells,target_pos,maxsteps=10**6):
    tape=dict(enumerate(cells))
    for n in range(1,maxsteps):
        b=tape.get(pos,0); tr=T[(st,b)]
        if tr is None: return ('HALT',n)
        w,d,ns=tr; tape[pos]=w; pos+=d; st=ns
        if st==2 and pos==target_pos:
            lo=min(min(tape),0); hi=max(max(tape),len(target_cells)-1)
            if all(tape.get(i,0)==(target_cells[i] if 0<=i<len(target_cells) else 0) for i in range(lo,hi+1)):
                return ('OK',n)
    return ('TIMEOUT',maxsteps)
fails=0
for tail in ([],[1,1,1,0],[1,1,1,1,1,1,0,1,1,1,0],[1,0,1,1,0,1,1,0]):
    for t in range(0,7):
        X=3*t+2
        left=tail+[1,1,0,1,1,0]+[1]*X+[0,0]
        cells=left+[0]*6
        pos=len(left)
        tgt=tail+[1]*(X+9)+[0,0]
        r=run_until(cells,pos,2,tgt+[0]*3,len(tgt))
        if r[0]!='OK':
            fails+=1; print('FAIL',tail,t,r)
for tail in ([1],[1,1,1],[1,1,1,0,1,1,1,1,1],[1,1,0,1,1,1,1,1]):
    for t in range(0,7):
        X=3*t+2
        left=tail+[0,1,1,0]+[1]*X+[0,0]
        cells=left+[0]*6
        pos=len(left)
        tgt=tail+[1]*(X+7)+[0,0]
        r=run_until(cells,pos,2,tgt+[0]*3,len(tgt))
        if r[0]!='OK':
            fails+=1; print('FAIL merge',tail,t,r)
if fails: sys.exit(1)
print('  OK: absorb and merge rules match concrete simulation for 4 tails x 7 values of t each.')
