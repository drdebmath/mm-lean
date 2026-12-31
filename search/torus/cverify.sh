#!/bin/zsh
# cverify.sh PRESET 'shape' lo hi [flags]: check a complete rule table on all C x R
# tori (lo <= C,R <= hi) with tsearch -preset, from the shape (V) and its
# 90-degree rotation (H).  Success = "nodes 1 sols 1" (no rule had to be added).
P=$1; shape="$2"; sh=($=2); lo=$3; hi=$4; shift 4
rot="$(( -sh[2] )) ${sh[1]} ${sh[3]} $(( -sh[5] )) ${sh[4]} ${sh[6]} $(( -sh[8] )) ${sh[7]} ${sh[9]}"
cd "$(dirname "$0")"
printf "    "; for R in {$lo..$hi}; do printf "%3d" $R; done; echo
for C in {$lo..$hi}; do
  printf "%3d " $C
  for R in {$lo..$hi}; do
    a=$(echo "$shape" | ./tsearch -fixed -preset $P "$@" -t $C $R | grep -c "nodes 1 sols 1")
    b=$(echo "$rot" | ./tsearch -fixed -preset $P "$@" -t $C $R | grep -c "nodes 1 sols 1")
    if [ $a = 1 ] && [ $b = 1 ]; then x=B; elif [ $a = 1 ]; then x=V; elif [ $b = 1 ]; then x=H; else x=.; fi
    printf "%3s" $x
  done; echo
done
