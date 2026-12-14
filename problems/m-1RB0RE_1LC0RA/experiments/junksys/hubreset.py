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
tmpl=sys.argv[1]
for y in (1,2):
    for x in (8,9,10,13):
        for a in (3,4,5,8,9,12):
            for b in (0,1,2,3,4,5,9,10,11):
                J=eval(tmpl)
                W='10'*x+'1'*y+J
                W2=hubstep(W)
                if W2 is None: print("HALT/NORET",x,y,a,b); continue
                x2,y2,J2=parse(W2)
                print(f"y={y} x={x} a={a} b={b}: x'={x2} y'={y2} J'={comp(J2) if J2 else '-'}  y'-2x={y2-2*x}")
