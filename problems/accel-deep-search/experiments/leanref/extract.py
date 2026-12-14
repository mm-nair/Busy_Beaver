import sys,re
src=open(sys.argv[1]).read().split("\n")
out=[]
i=0
while i<len(src) and not src[i].startswith("abbrev target"): i+=1
i+=1
while i<len(src) and (src[i].startswith("  ") or src[i].strip()==""): i+=1
start=i
end=None
for j in range(start,len(src)):
    if src[j].startswith("def next") or src[j].startswith("def highLevelNext"):
        pass
    if re.match(r"^(private theorem|theorem|private lemma|lemma|/-! ## (Stack|Shift|Coordinate|Local|Canonical|Encoding|Tape|Block|Raw|Sweep|Macro|Helper|Concrete|Intermediate|Bridge)|private def cfg|section|namespace)",src[j]):
        end=j; break
block=src[start:end]
res=[]; skip=False
for l in block:
    if re.match(r"^def encode|^private def enc|^def enc",l): skip=True; continue
    if skip:
        if l.strip()=="" : skip=False
        continue
    if "Cfg " in l or "ListBlank" in l: continue
    res.append(l)
txt="\n".join(res)
txt=re.sub(r"/--.*?-/","",txt,flags=re.S)
print(txt)
