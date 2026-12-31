"""Sweep of Shrink under interrupted moves, 120-digit arithmetic (tolerance 1e-90)."""
import random, sys, types, math as _m
import mpmath as mp
mp.mp.dps = 120
import shrink_sim as s
s.math = types.SimpleNamespace(dist=lambda p, q: mp.sqrt((p[0]-q[0])**2 + (p[1]-q[1])**2),
                               hypot=lambda x, y: mp.sqrt(x*x + y*y), pi=_m.pi, cos=_m.cos, sin=_m.sin)
s.EPS = mp.mpf('1e-90')
from collections import Counter
tally = Counter(); seed = 0
DELTA = sys.argv[1] if len(sys.argv) > 1 else '0.05'
for kind in ['random', 'collinear', 'grid', 'symcentre', 'deep']:
    for n in [3, 4, 5, 6, 7, 8]:
        for adv in ['early', 'random']:
            for t in range(3):
                for act in ['random', 'all']:
                    seed += 1; rng = random.Random(seed)
                    P = [(mp.mpf(x), mp.mpf(y)) for x, y in s.gen(kind, n, rng)]
                    res = s.run(P, mp.mpf(DELTA), adv, rng, maxr=3000, act=act)
                    tally[(res[0], DELTA)] += 1
                    print(kind, n, adv, act, seed, res, flush=True)
print(dict(tally))
