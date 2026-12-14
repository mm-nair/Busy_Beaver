import sys
def step(a,b,c):
    if a==0:
        if c==0: return None if b%2 else (0,0,b//2+1)
        if c==1: return (b+2,0,1)
        return (b+3,0,c-1)
    if b==0:
        if c==0: return (a,0,1)
        if c==1: return (a-1,4,0)
        return (a-1,5,c-2)
    if b==1:
        if c==0: return (a-1,0,1)
        if a==1: return (2,0,c+1)
        return (a-2,4,c)
    if b==2: return (a-1,0,c+2)
    if a==1: return (b+1,0,c+1)
    return (a-2,b+3,c)
if __name__=="__main__":
  pass
  s=(0,0,1); N=int(sys.argv[1])
  for n in range(N):
      if s[0]==0: print(n,s)
      s2=step(*s)
      if s2 is None: print("HALT",n,s); break
      s=s2
