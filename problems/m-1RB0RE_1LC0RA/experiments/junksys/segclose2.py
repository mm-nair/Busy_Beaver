import random,re,sys
from failin_lib import hubstep
RJ=re.compile(sys.argv[2])
GLS=sys.argv[5].split(',')
random.seed(int(sys.argv[1]))
def rand_hub():
    x=random.randint(1,20); y=random.randint(0,8)
    J=''
    for s in range(random.randint(0,6)):
        g=random.choice(GLS).replace('Z','0'*random.randint(0,6))
        J+=g+'01'*random.randint(1,10)+'1'*random.randint(0,10)
    return '10'*x+'1'*y+J
def parse(W):
    i=0
    while W[i:i+2]=='10': i+=2
    while W[i:i+1]=='1': i+=1
    return W[i:]
bad=0;cnt=0
for t in range(int(sys.argv[3])):
    W=rand_hub()
    if not RJ.match(parse(W)): continue
    cnt+=1
    for c in range(int(sys.argv[4])):
        W2=hubstep(W)
        if W2 is None: print("HALT",W); sys.exit()
        J2=parse(W2)
        if not RJ.match(J2):
            bad+=1
            if bad<15: print("OUT from J=",parse(W),"->",J2)
            break
        W=W2
print("tested",cnt,"bad",bad)
