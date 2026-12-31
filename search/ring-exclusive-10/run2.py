import sys, mc, explore as X, rules
from math import gcd
X.K = int(sys.argv[1])
for n in range(int(sys.argv[2]), int(sys.argv[3])):
    if gcd(n, X.K) != 1: continue
    ns, bad, cyc = mc.check(rules.rule_star, X.K, n)
    print(n, ns, 'bad', len(bad), bad[:3], 'cycle', cyc[:1], flush=True)
