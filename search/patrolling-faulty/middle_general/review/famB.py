"""Re-check of the K=5 bounce family found by targeted.py:
lane = X, R(h), Y, L(g), X, Y (period 8 at h+g=1), lane 2 = copy or mirror shifted."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from rev import Sched, cyc_len
def mir(c): return [(1-x, w) for x, w in c]
def lane(h, g): return [(0.0, 0), (1.0, 0), (1-h, 0), (1.0, 0), (0.0, 0), (g, 0), (0.0, 0), (1.0, 0)]
c = lane(0.2, 0.8)
for c2, nm in ((c, 'copy'), (mir(c), 'mirror')):
    v, b = Sched(c, c2, 3.0).mu(5, 2000, cap=15, ret_b=True)
    print(nm, 'phase 3', v, 'worst b', b)
best = (9, None)
for h in np.linspace(0.05, 0.95, 19):
    for g in np.linspace(0.05, 0.95, 19):
        cc = lane(h, g); P = cyc_len(cc)
        for c2 in (cc, mir(cc)):
            for ph in np.linspace(0, P, 32, endpoint=False):
                v = Sched(cc, c2, ph).mu(5, 40, cap=15)
                if v < best[0] - 1e-9: best = (v, (round(h, 3), round(g, 3), round(ph, 3), c2 is cc))
print('scan min', best)
h, g, ph, cp = best[1]; cc = lane(h, g)
print('dense', Sched(cc, cc if cp else mir(cc), ph).mu(5, 2000, cap=15, ret_b=True))
