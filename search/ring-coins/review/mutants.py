"""Mutation controls for indep.py: the checker must reject broken variants."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import indep
orig = indep.actions
def rp_always_move(c, i, n, coin=True, literal_B=False):
    a = orig(c, i, n, coin, literal_B)
    return [(1, -1)] if a == [(0,), (1, -1)] else a
def drop_rl2(c, i, n, coin=True, literal_B=False):
    ga = indep.gaps(c, i, 1, n); gb = indep.gaps(c, i, -1, n)
    if (1, n - 6, 2) in (ga, gb): return [(0,)]
    return orig(c, i, n, coin, literal_B)
for name, f in (('RP deterministic move', rp_always_move), ('RL2 removed', drop_rl2)):
    indep.actions = f
    for n in (12, 15):
        print(name, n, indep.check(n, 'ssync')[0])
indep.actions = orig
