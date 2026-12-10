#!/usr/bin/env bash
D=$1; A=$2; L=$3; S=$4
mkdir -p $D/gen
for f in $(grep -l "^def next" $A/*/*.lean); do
  n=$(basename $f .lean); n=${n#M_}; tm=${n//HHH/---}
  grep -qx "$tm" $S/data/BB6_holdouts_515.txt || continue
  out=$D/gen/$n
  { cat $D/prelude.lean; python3 -I $D/extract.py $f; cat <<'EOT'

def State.summary (_ : State) : String := ""

EOT
  cat $D/loop.lean; } > $out.lean
  if (cd $D/gen && $L/lean -c $n.c $n.lean > $n.err 2>&1 && $L/leanc -O3 $n.c -o $n.bin >> $n.err 2>&1); then echo "OK $n"; else echo "FAIL $n $(head -c 200 $out.err | tr '\n' ' ')"; fi
done
