import csv,sys,os,glob
from collections import defaultdict
from tables import table_key
S=sys.argv[1]
hold=[l.strip() for l in open(S+"/data/BB6_holdouts_515.txt") if l.strip()]
hk=defaultdict(list)
for h in hold: hk[table_key(h)].append(h)
solved={}
for r in list(csv.reader(open(S+"/data/sheet.csv")))[1:]:
    tm=r[0].strip()
    if r[1] in ("NONHALT","HALT") and len(tm)==41: solved[tm]="sheet:"+r[1]
for f in glob.glob(sys.argv[2]+"/NonHalt/*.lean")+glob.glob(sys.argv[2]+"/Halt/*.lean"):
    n=os.path.basename(f)[2:-5].replace("HHH","---")
    if len(n)==41: solved[n]=("cryptidsLean:"+("NONHALT" if "/NonHalt/" in f else "HALT"))
hits=0
for tm,how in solved.items():
    k=table_key(tm)
    if k in hk and tm not in hold:
        hits+=1; print(how, tm, "<->", hk[k])
print("solved machines sharing a table with an open holdout:",hits)
