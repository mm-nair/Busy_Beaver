import sys
sys.path.insert(0,'.')
import gen431 as g
def stop(tape,kind):
    if kind!="extend" or tape.state!=0: return False
    s=tape.segs[tape.si][1]; o=tape.off
    return o>=2 and s[o-1]==1 and s[o-2]==0
if __name__=="__main__":
  tape=g.Tape([("lit","0"),("blk","1","y"),("lit","111"),("blk","01","x"),("lit","0")],4,0,0)
  events,used=g.run(tape,stop,allow_peel=False)
  for e in events: print(e[0], e[1])
  print(used)
