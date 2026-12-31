#!/bin/sh
# Part 1 (c), stage 2: the 19 views of fix19.txt fixed except the ones freed ($1 = number freed: 1 or 2);
# grid list: thin first (side 2, 3), then 4..9.
L=""; for a in 2 3 4 5 6 7 8 9; do for b in 2 3 4 5 6 7 8 9; do L="$L$a,$b;"; done; done
L="2,3;3,2;2,4;4,2;2,5;5,2;3,3;3,4;4,3;3,5;5,3;$L"
python3 - "$1" <<'PY' > /tmp/claude-501/-Users-debasish-Research-Lean/8ca66e4e-29bf-4b5b-84fa-cd6e164b9476/scratchpad/fixsets.txt
import sys, itertools
F = open('fix19.txt').read().strip().split(';')
for S in itertools.combinations(range(len(F)), int(sys.argv[1])):
    print(' '.join(str(i) for i in S) + '|' + ';'.join(f for i, f in enumerate(F) if i not in S))
PY
while IFS='|' read -r S FIX; do
  echo "free $S: $(RUN=none FIX="$FIX" ./local_search ${TL:-3} "$L" 2>/dev/null | tail -1 | sed 's/run none excl 1 maxv 1000//')"
done < /tmp/claude-501/-Users-debasish-Research-Lean/8ca66e4e-29bf-4b5b-84fa-cd6e164b9476/scratchpad/fixsets.txt
