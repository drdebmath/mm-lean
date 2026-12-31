import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from vev import evaluate, lane_len
import numpy as np
# crossings with an internal wiggle near the start end (never touching 0/1 inside)
for K in (5,):
    for p in (0.02, 0.05, 0.1):
        q = 0.0005
        l1 = [(0.0,0),(p,0),(q,0),(1.0,0),(1-p,0),(1-q,0)]
        l2 = [(1.0,0),(1-p,0),(1-q,0),(0.0,0),(p,0),(q,0)]
        P = lane_len(l1); best=(9,)
        for ph in np.linspace(0,P,25)[:-1]:
            r,b = evaluate(l1,l2,ph,K,nb=600)
            if r<best[0]: best=(r,ph,b)
        print('K',K,'p',p,'P',round(P,3),best)
