import sys
sys.path.insert(0,'.')
import gen431 as g
g.RIGHT[0]="r"
g.WATCH[0]=lambda t: t.si==0 and t.state==0
segs=[("lit","1"),("blk","10","(m + 3)"),("lit","1"),("blk","01","(k + 2)")]
tape=g.Tape(segs,2,0,0)
ev,used=g.run(tape,lambda t,k:False,max_steps=5000,allow_peel=True)
for e in ev:
    s=e[1]; print(e[0],' '.join((a[1]+'^'+a[2]) if a[0]=='blk' else '['+a[1]+']' for a in s[0]),'si',s[1],'off',s[2],s[3])
print(used)
