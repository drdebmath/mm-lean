import sys, mc, explore as X, rules
from math import gcd
X.K = int(sys.argv[1])
K = X.K
fam = {}
for n in range(K + 3, int(sys.argv[2])):
    if gcd(n, K) != 1: continue
    for g in set(X.canon(g) for g in mc.comps(n - K, K)):
        if X.is_block(g) or not rules.special(g): continue
        a = rules.axis_robot(g)
        if g[a] >= 1: continue
        # pattern: replace values equal to M by 'M'
        M = max(g)
        pat = tuple('M' if v == M else v for v in g)
        fam.setdefault(pat, []).append(n)
for p, ns in sorted(fam.items(), key=lambda t: str(t)):
    print(p, ns[:6], len(ns))
