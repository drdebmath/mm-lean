#!/bin/sh
# Regenerates every log of this directory (single core, about 3 CPU-minutes in total).
# The replay needs the authors' animation file: set ANIM=/path/to/range-1_3-robots_3-colors.html
set -e
cd "$(dirname "$0")"
P=../../.venv/bin/python
$P vone33.py check 3 16 3 16 --verbose            > check_3_16_allstarts.log
$P vone33.py check 3 16 3 16 --start=designated  > check_3_16_designated.log
$P vone33.py check 3 16 3 16 --start=corner      > check_3_16_corner.log
$P fastcheck.py 3 16 3 16 --compare              > fastcheck_designated_3_16_compare.log
$P fastcheck.py 3 16 3 16 --start=all --compare  > fastcheck_allstarts_3_16_compare.log
$P fastcheck.py 3 32 3 32                        > fastcheck_designated_3_32.log
$P fastcheck.py 3 32 3 32 --start=corner         > fastcheck_corner_3_32.log
$P fastcheck.py 3 24 3 24 --start=all            > fastcheck_allstarts_3_24.log
$P period.py 3 16 3 16                           > period_3_16.log
$P thin.py 1 64                                  > thin_1_64.log
$P vone33.py check 1 2 3 10 --verbose            > vone33_on_thin_grids.log
$P vone33.py check 3 10 1 2 --verbose           >> vone33_on_thin_grids.log
$P trace.py 5 6 161 --start=corner               > trace_5x6_corner.log
{
  for m in --mutate=U6:0:L --mutate=C4:0:L --mutate=U7:1 --drop=U9 --drop=C2 --mutate=T4:2:F --drop=G1 --mutate=U3:0:X; do
    echo "== vone33.py check 3 8 3 8 $m  (first failing grids)"
    $P vone33.py check 3 8 3 8 $m --verbose | grep -v " OK$" | head -4
  done
  $P thin.py --mutate
} > mutation_tests.log
if [ -n "$ANIM" ]; then $P -I replay_animation.py "$ANIM" > replay_animation.log; fi
echo done
