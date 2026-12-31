#!/bin/zsh
# indep_classes.sh C R INITFILE [flags]: run indep on every line of a gen_pair.py file
cd "$(dirname "$0")"; C=$1; R=$2; F=$3; shift 3
grep -v '^#' $F | while read l; do ./indep "$@" $C $R $=l | grep -v '^#' | grep -v -F '  SOL ['; done
