import sys
sys.setrecursionlimit(10000)
from xcheck import M
name=sys.argv[1]; N=int(sys.argv[2])
tm,nx,enc,s=M[name]
for i in range(N+1): s=nx(s)
print(name,str(s)[:300])
