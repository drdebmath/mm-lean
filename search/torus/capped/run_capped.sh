#!/bin/zsh
# Re-run the initial configurations whose search hit the node cap (300000) with a
# ten times larger cap (3000000).  The inits are the ones the sweep of Section 6.4
# of proof/torus-two-colours.md left open; a run with `caphits 0` is exhaustive.
#
#   ./search/torus/capped/run_capped.sh
#
# The four tori are 21x30, 24x27, 24x30 and 27x30.  The capped inits are read back
# from the logs of the first sweep, so nothing else has to be kept.
cd "$(dirname "$0")/.."
CAP=3000000
out=capped
mkdir -p $out

# the initial configurations whose first run was not exhaustive
for t in 21x30 24x27 24x30 27x30; do
  grep "^INIT" sweep_big/pair_${t}.log | grep -v "caphits 0" | sed 's/^INIT //; s/ *|.*//' \
    > $out/inits_${t}_capped.txt
done

# 27x30 has the most open inits: split it in two, so that four processes run at once
split_file() {  # split_file FILE N OUTPREFIX
  local f=$1 n=$2 p=$3
  local total=$(grep -c . "$f")
  local i=0
  while read -r line; do
    echo "$line" >> ${p}_$(( i % n ))
    i=$(( i + 1 ))
  done < "$f"
}

: > $out/part_27x30_0; : > $out/part_27x30_1
split_file $out/inits_27x30_capped.txt 2 $out/part_27x30

( cat $out/part_27x30_0 | ./tsearch -cap $CAP -t 27 30 > $out/run_27x30_a.log 2>&1 ) &
( cat $out/part_27x30_1 | ./tsearch -cap $CAP -t 27 30 > $out/run_27x30_b.log 2>&1 ) &
( cat $out/inits_24x27_capped.txt | ./tsearch -cap $CAP -t 24 27 > $out/run_24x27.log 2>&1 ) &
( cat $out/inits_24x30_capped.txt | ./tsearch -cap $CAP -t 24 30 > $out/run_24x30.log 2>&1 ) &
wait
# 21x30 has a single open init
cat $out/inits_21x30_capped.txt | ./tsearch -cap $CAP -t 21 30 > $out/run_21x30.log 2>&1

echo "ALL DONE"
grep -h "^# done" $out/run_*.log
