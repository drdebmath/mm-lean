import itertools, mc, explore as X, rules
from override import twin_options
X.K = 7; K = 7
for n in (10,):
    sts = sorted(set(X.canon(g) for g in mc.comps(n - 7, 7)))
    sym = [g for g in sts if not X.is_block(g) and rules.axis_robot(g) is not None]
    print(sym)
    choices = []
    for g in sym:
        o = [rules.rule_star(g)] + twin_options(g)
        a = rules.axis_robot(g)
        if g[a] >= 1 and [(a,1),(a,-1)] not in o: o.append([(a,1),(a,-1)])
        choices.append(o)
    for pick in itertools.product(*choices):
        tab = dict(zip(sym, pick))
        R = lambda h: tab.get(h) or rules.rule_star(h)
        ns, bad, cyc = mc.check(R, 7, n)
        if not bad and not cyc: print('OK', tab); break
