import sys
def bump2(L): return (1,[]) if not L else (L[0]+2,L[1:])
def d0Out(R):
    if not R: return [0]
    if len(R)==1: return [R[0]+1]
    return [R[1]+R[0]+2]+R[2:]
def scan(a,L,R):
    while True:
        if not R: return None
        if R==[0]:
            b,Lp=bump2(L); return (b,Lp,[a+2,0])
        if R[0]==0:
            b,Lp=bump2(L); return (b,Lp,[a+R[1]+3]+d0Out(R[2:]))
        if R[0]==1:
            L=[a]+L; a=0; R=R[1:]; continue
        return (a+2,L,[R[0]-2]+d0Out(R[1:]))
if __name__=="__main__":
  pass
  s=(1,[],[0,0])
  N=int(sys.argv[1]); show=int(sys.argv[2])
  for n in range(N):
      if n<show: print(n,s)
      s=scan(*s)
      if s is None: print("HALT",n); break
  print(len(s[1]),len(s[2]),s[2][-5:],s[0])
