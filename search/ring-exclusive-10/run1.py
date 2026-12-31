import sys, mc, explore as X, rules
X.K = 7
for n in map(int, sys.argv[1:]):
    ns, bad, cyc = mc.check(rules.rule1, 7, n)
    print(n, ns, 'bad', len(bad), bad[:6], 'cycle', cyc[:1])
