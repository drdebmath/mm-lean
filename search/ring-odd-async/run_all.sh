#!/bin/sh
# Model-check the transcription of Exploration-odd (fixed and literal) for odd n.
# Usage: sh run_all.sh   (from this directory; needs ../../.venv)
cc -O2 -o mc mc.c
mkdir -p tables
for n in 5 7 9 11 13 15 17 19 21; do
  for v in fixed literal; do
    ../../.venv/bin/python paper.py $n $v tables/paper-$v-$n.txt
    echo "== Exploration-odd ($v), n=$n"
    ./mc tables/paper-$v-$n.txt ssync | grep -E "^n="
    ./mc tables/paper-$v-$n.txt async | grep -E "^n="
  done
done
