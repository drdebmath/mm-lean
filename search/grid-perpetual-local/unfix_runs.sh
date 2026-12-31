#!/bin/sh
# Part 1 (c), stage 1: grids with both sides in 4..9, every placement of the adjacent pattern;
# the 20 views of NEW_EXCL used on the designated runs are fixed, except the one freed.
USED="0,0,0,0 0,2,0,0 0,2,0,1 0,2,1,0 1,0,0,0 1,0,1,0 1,2,0,0 1,2,0,1 1,2,1,0 1,3,0,0 1,3,0,1 1,3,1,0 1,4,0,1 1,4,1,0 2,0,0,0 2,0,1,0 2,2,0,0 2,2,0,1 2,3,0,1 2,3,1,0"
L=""; for a in 4 5 6 7 8 9; do for b in 4 5 6 7 8 9; do L="$L$a,$b;"; done; done
for free in $USED; do
  FIX=$(python3 -c "
from sim import NEW_EXCL
used='$USED'.split(); free=tuple(map(int,'$free'.split(',')))
print(';'.join('%d,%d,%d,%d,%d,%d'%(k+NEW_EXCL[k]) for k in map(lambda s: tuple(map(int,s.split(','))), used) if k!=free))")
  echo "free $free: $(RUN=none FIX="$FIX" ./local_search ${TL:-5} "$L" 2>/dev/null | tail -1)"
done
