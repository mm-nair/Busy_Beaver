import sys
tm="1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"
T={}
for i,g in enumerate(tm.split("_")):
    for b in range(2):
        t=g[3*b:3*b+3]
        T[(i,b)]=None if t[2]=="-" else (int(t[0]),1 if t[1]=="R" else -1,ord(t[2])-65)
def run(st,side,n):
    cells=[1]*n
    pos=0 if side=="L" else n-1
    s=st;k=0
    while 0<=pos<n:
        tr=T[(s,cells[pos])]
        if tr is None: return ("H",)
        v,d,ns=tr;cells[pos]=v;pos+=d;s=ns;k+=1
        if k>10**5: return ("loop",)
    return ("R" if pos>=n else "L","ABCDEF"[s],k,"".join(map(str,cells)))
for st in range(6):
    for side in "LR":
        print("ABCDEF"[st],"enter from",side,[run(st,side,n) for n in range(1,9)])
