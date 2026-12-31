"""Collinear starts, interrupted moves: run each case with its own rng seed in float, and re-run every
float failure in 120-digit arithmetic with the same seed."""
import random, sys, types, math as _m
import shrink_sim as s

def hp_on():
    import mpmath as mp
    mp.mp.dps = 120
    s.math = types.SimpleNamespace(dist=lambda p, q: mp.sqrt((p[0]-q[0])**2 + (p[1]-q[1])**2),
                                   hypot=lambda x, y: mp.sqrt(x*x + y*y), pi=_m.pi, cos=_m.cos, sin=_m.sin)
    s.EPS = mp.mpf('1e-90'); return mp

pts = [[(2.9, 0.0), (3.7, 0.0), (5.1, 0.0), (6.2, 0.0), (6.3, 0.0), (8.6, 0.0), (8.9, 0.0)],
       [(0.9, 0.0), (3.0, 0.0), (7.2, 0.0), (7.6, 0.0), (8.0, 0.0), (8.9, 0.0), (9.2, 0.0), (9.8, 0.0)]]
mode = sys.argv[1]
bad = []
if mode == 'float':
    for k, P in enumerate(pts):
        for seed in range(int(sys.argv[2])):
            res = s.run(P, 1e-3, 'early', random.Random(seed), maxr=2500, act='random')
            if res[0].startswith('BAD'): print(k, seed, res, flush=True)
else:
    mp = hp_on()
    k, seed = int(sys.argv[2]), int(sys.argv[3])
    P = [(mp.mpf(x), mp.mpf(y)) for x, y in pts[k]]
    print(k, seed, s.run(P, mp.mpf('1e-3'), 'early', random.Random(seed), maxr=2500, act='random'))
