"""For every peel configuration S (symmetric, X blocked, not the block), the largest number
of moves, over all SSYNC branches, before lambda exceeds lambda(S) or the block is reached."""
import sys, mc, explore as X, rules
from math import gcd
from functools import lru_cache
X.K = 7
def succs(g):
    return [X.canon(h) for _, h in mc.ssync_succ(rules.rule_star(g), g, 7)]
def depth(S):
    L = X.lam(S)
    @lru_cache(None)
    def d(g, budget):
        if X.is_block(g) or X.lam(g) > L: return 0
        if budget == 0: return 99
        return 1 + max(d(h, budget - 1) for h in succs(g))
    return d(S, 30)
for n in range(int(sys.argv[1]), int(sys.argv[2])):
    if gcd(n, 7) != 1: continue
    worst = (0, None)
    for g in set(X.canon(g) for g in mc.comps(n - 7, 7)):
        if X.is_block(g): continue
        a = rules.axis_robot(g)
        if a is None or g[a] >= 1: continue
        t = depth(g)
        if t > worst[0]: worst = (t, g)
    print(n, worst, flush=True)
