#!/bin/sh
# runjob.sh OUTDIR C R [tsearch flags...]: adjacent-pair inits of C x R, one log per torus
cd "$(dirname "$0")"
out=$1; C=$2; R=$3; shift 3
mkdir -p $out
[ -f sweep/inits_${C}x${R}.txt ] || .venv/bin/python gen_pair.py $C $R > sweep/inits_${C}x${R}.txt
./tsearch "$@" -t $C $R < sweep/inits_${C}x${R}.txt > $out/pair_${C}x${R}.log 2> $out/pair_${C}x${R}.err
