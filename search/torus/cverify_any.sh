#!/bin/zsh
# cverify_any.sh PRESET lo hi [flags]: for every C x R torus (lo <= C <= R <= hi), count the
# adjacent-pair initial configurations (up to torus symmetries, colours fixed) from which the
# complete rule table PRESET explores the torus (tsearch -fixed: rules are never added).
cd "$(dirname "$0")"
P=$1; lo=$2; hi=$3; shift 3
for C in {$lo..$hi}; do for R in {$C..$hi}; do
  f=sweep/inits_${C}x${R}_nocol.txt
  [ -f $f ] || .venv/bin/python gen_pair.py $C $R 2 nocolsym > $f
  out=$(./tsearch -fixed -preset $P "$@" -t $C $R < $f)
  ok=$(echo "$out" | grep -c "sols 1"); cap=$(echo "$out" | grep INIT | grep -vc "caphits 0")
  first=$(echo "$out" | grep "sols 1" | head -1 | cut -d'|' -f1 | sed 's/INIT //')
  echo "$C $R good_inits=$ok caphit_inits=$cap first=[$first]"
done; done
