#!/bin/sh
# run_all.sh C R [flags]: lemma-free sweep, every initial configuration (gen_pair.py C R 2 all)
cd "$(dirname "$0")"
C=$1; R=$2; shift 2; tag=$(echo "$*" | tr -d ' -')
./tsearch "$@" -cap 300000 -t $C $R < sweep_all/inits_${C}x${R}_all.txt > sweep_all/all_${C}x${R}${tag}.log 2> sweep_all/all_${C}x${R}${tag}.err
