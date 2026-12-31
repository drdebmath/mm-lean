#!/bin/sh
cd "$(dirname "$0")"
while pgrep -f "cat jobs2.txt" > /dev/null; do sleep 20; done
./cverify.sh alg_line111.preset "0 0 1 0 1 1 0 2 1" 4 40 -cap 300000 > alg_line111_verify_4_40.txt &
cat jobs3.txt | xargs -P 2 -L 1 ./runjob.sh
wait
