import sys
sys.path.insert(0,'.')
from y2cases import *
import itertools
def allok(cases):
    bad=[c for c in cases if attempt(c)[0]!="ok"]
    return bad
for A in range(1,9):
    for B in range(1,8):
        cases=[("H",a,b) for a in list(range(A))+[("s",A)] for b in [0]+list(range(3,B))+[("s",B)] if not (isinstance(b,int) and b<3 and b!=0)]
        bad=allok(cases)
        if not bad: print("H minimal A",A,"B",B,"cases",len(cases)); break
    else: continue
    break
