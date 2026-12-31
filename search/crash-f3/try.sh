#!/bin/sh
# usage: try.sh RULES [lo hi]  -- offset start; summary for F=0..3 and first F=3 failure trace
S="-3:1 -2:2 -1:0 1:0 1:1 2:2"; lo=${2:-8}; hi=${3:-30}
for F in 0 1 2 3; do QUIET=1 ./ring6 "$1" $F $lo $hi "$S" | grep "^n=" | awk -v F=$F '{split($1,a,"="); if($3=="FAIL") f=f" "a[2]; else p++} END{print " F=" F " pass " p+0 " fail:" f}'; done
for F in 1 2 3; do first=$(QUIET=1 ./ring6 "$1" $F $lo $hi "$S" | grep "^n=" | grep FAIL | head -1 | sed 's/n=\([0-9]*\).*/\1/'); if [ -n "$first" ]; then ./ring6 "$1" $F $first $first "$S" | cut -c1-90 | tail -16; break; fi; done
