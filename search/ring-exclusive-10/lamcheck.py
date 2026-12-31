"""Sanity check of Lemmas 1-2: every rigid move and every axis-robot move strictly increases
lambda; only peel moves can decrease it."""
import sys, mc, explore as X, rules
from math import gcd
X.K = K = int(sys.argv[1])
for n in range(K + 3, int(sys.argv[2])):
    if gcd(n, K) != 1: continue
    viol = 0; dec = 0
    for g in set(X.canon(g) for g in mc.comps(n - K, K)):
        if X.is_block(g): continue
        E = rules.rule_star(g)
        a = rules.axis_robot(g)
        kind = 'rigid' if a is None else ('axis' if g[a] >= 1 else 'peel')
        for mvs, h in mc.ssync_succ(E, g, K):
            if X.lam(h) <= X.lam(g):
                if kind == 'peel': dec += 1
                else: viol += 1
    print(n, 'violations', viol, 'peel decreases', dec, flush=True)
