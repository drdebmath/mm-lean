#!/bin/bash
# verify_range.sh PRESET "INIT" lo hi : check a complete rule table on every C x R torus, lo <= C,R <= hi (one t4 run per torus)
pre=$1; init=$2; lo=$3; hi=$4; bad=0; n=0
for C in $(seq $lo $hi); do for R in $(seq $lo $hi); do
  out=$(echo "$init" | ./t4 -fixed -loose -cap 4000000 -preset $pre -t $C $R | grep INIT)
  n=$((n+1))
  case "$out" in *"sols 1"*) ;; *) echo "FAIL $C x $R: $out"; bad=$((bad+1));; esac
done; done
echo "$pre from [$init]: $n tori ($lo..$hi)^2, failures $bad"
