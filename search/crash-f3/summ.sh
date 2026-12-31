#!/bin/sh
# usage: summ.sh RULES F lo hi  -> list of failing n (two caterpillars back to back)
S="-3:1 -2:2 -1:0 0:0 1:2 2:1"
QUIET=1 ./ring6 "$1" "$2" "$3" "$4" "$S" | grep "^n=" | awk -v F="$2" '{split($1,a,"="); if($3=="FAIL") f=f" "a[2]; else p++} END{print "F=" F " pass " p+0 " fail:" f}'
