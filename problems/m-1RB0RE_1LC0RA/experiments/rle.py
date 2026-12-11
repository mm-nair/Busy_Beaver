import sys
def comp(t):
    out=[];i=0;lit=""
    while i<len(t):
        best=(0,1,1)
        for p in range(1,9):
            blk=t[i:i+p]
            if len(blk)<p: break
            r=1
            while t[i+r*p:i+(r+1)*p]==blk: r+=1
            if r>=3 and r*p>best[0]: best=(r*p,p,r)
        if best[0]:
            if lit: out.append(lit); lit=""
            out.append(f"({t[i:i+best[1]]})^{best[2]}"); i+=best[0]
        else:
            lit+=t[i]; i+=1
    if lit: out.append(lit)
    return " ".join(out)
def main():
  for line in sys.stdin:
      f=line.split()
      if len(f)==4: print(f[0],f[1],f[2],comp(f[3]))
      else: print(line.strip())
if __name__=="__main__": main()
