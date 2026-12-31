import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from vev import evaluate, lane_len
import numpy as np
# R1: X, Y, Lb(D) ; R2 = 1 - R1 (same timing)
for K in (5, 7):
    m = (K-1)//2
    for D in (0.02, 0.05, 0.1, 0.2):
        l1 = [(0.0, 0), (1.0, 0), (0.0, 0), (D, 0)]
        l2 = [(1.0, 0), (0.0, 0), (1.0, 0), (1-D, 0)]
        P = lane_len(l1)
        best = (9, None)
        for ph in np.linspace(0, P, 41)[:-1]:
            r, b = evaluate(l1, l2, ph, K, nb=1000)
            if r < best[0]: best = (r, ph, b)
        print('K', K, 'D', D, 'P', P, 'best over phase', best)
