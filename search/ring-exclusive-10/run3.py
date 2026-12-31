import sys, mc, explore as X, overrides
from math import gcd
X.K = 7
for n in map(int, sys.argv[1:]):
    ns, bad, cyc = mc.check(overrides.rule_with_overrides, 7, n)
    print(n, ns, 'bad', len(bad), bad[:3], 'cycle', cyc[:1], flush=True)
