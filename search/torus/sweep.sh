#!/bin/sh
# usage: sweep.sh C R [extra tsearch flags]  -> sweep/pair_CxR[flags].log
cd "$(dirname "$0")"
C=$1; R=$2; shift 2
tag=$(echo "$*" | tr -d ' -')
[ -f sweep/inits_${C}x${R}.txt ] || .venv/bin/python gen_pair.py $C $R > sweep/inits_${C}x${R}.txt
./tsearch "$@" -t $C $R < sweep/inits_${C}x${R}.txt > sweep/pair_${C}x${R}${tag}.log
