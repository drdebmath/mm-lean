"""Re-run the adversarial lone-robot experiment in 120-digit arithmetic (mpmath), tolerance 1e-90,
to separate floating-point artefacts from real safety violations."""
import random, sys, types, math as _m
import mpmath as mp
mp.mp.dps = 120
import shrink_sim as s
shim = types.SimpleNamespace(dist=lambda p, q: mp.sqrt((p[0]-q[0])**2 + (p[1]-q[1])**2),
                             hypot=lambda x, y: mp.sqrt(x*x + y*y), pi=_m.pi, cos=_m.cos, sin=_m.sin)
s.math = shim
s.EPS = mp.mpf('1e-90')
import adv_lone
adv_lone.math = shim
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
for trial in range(12):
    n = rng.choice([5, 7, 9]); pos = s.gen('symcentre', n, rng)
    pos = [(mp.mpf(x), mp.mpf(y)) for x, y in pos]
    for delta in [0.05, 0.01]:
        for act in ['all', 'random']:
            if n != 5 and act == 'random':
                continue
            print(n, delta, act, s.run(pos, mp.mpf(delta), 'early', rng, maxr=4000, act=act), flush=True)
