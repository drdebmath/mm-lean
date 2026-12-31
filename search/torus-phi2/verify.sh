#!/bin/bash
# verify.sh SOLFILE "INIT LINE" lo hi : check the complete rule table on every C x R torus, lo <= C,R <= hi
f=$1; init=$2; lo=$3; hi=$4
awk '/^RULE/{print $2, ($NF=="Idle"?"I":$NF)}' $f | sort -u > /tmp/$$.pre
bad=0
for C in $(seq $lo $hi); do for R in $(seq $lo $hi); do
  out=$(echo "$init" | ./t4 -fixed -loose -cap 200000 -preset /tmp/$$.pre -t $C $R | grep INIT)
  case "$out" in *"sols 1"*) ;; *) echo "FAIL $C x $R: $out"; bad=$((bad+1));; esac
done; done
echo "$f: failures $bad"
rm /tmp/$$.pre
