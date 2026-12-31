import sys
from collections import Counter
from tokens import tokens
from validate_local import load
T = load(sys.argv[1])
allL = Counter()
for m in range(2, 25):
    for n in range(2, 25):
        x = (m // 2, n // 2 - 1, 0, m // 2, n // 2, 1) if n >= 2 else None
        t0, P, toks = tokens(T, m, n, x)
        Ls = Counter(d for k, i, d, z in toks if k == 'L')
        key = tuple(sorted((d, c) for d, c in Ls.items() if d not in (1, 5)))
        allL[(min(m, 4) if min(m,n) > 3 else 'thin', key)] += 1
for k, v in sorted(allL.items(), key=str): print(k, v)
