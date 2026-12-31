import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'middle_general'))
import numpy as np
from vev import evaluate, lane_len
def lane(h, g): return [(0.0,0),(1.0,0),(1-h,0),(1.0,0),(0.0,0),(g,0),(0.0,0),(1.0,0)]
for h in (0.3,0.5,0.7):
    l = lane(h,1-h); P = lane_len(l)
    r, ab, bs, out = evaluate(l, l, P/2, 5, nb=200, per_b=True)
    print('h',h,'P',P,'max',r,'at',ab)
    tight = bs[out>3-1e-6]
    print('  tight levels', np.round(tight,4)[:40])
    for b in (0.01,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,0.99):
        i = np.argmin(abs(bs-b)); print('   b=%.3f mu=%.4f'%(bs[i],out[i]))
