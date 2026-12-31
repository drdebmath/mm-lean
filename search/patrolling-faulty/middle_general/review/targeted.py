"""Targeted families aimed at the tight points of Theorem O (K=7) and of the conjecture (K=5).
(A) lane1 = X, Y, L(D) ; lane2 = X, Y, R(D') (independent depths), phases scanned;
(B) lane1 = X, R(h), Y, L(g), X, Y ; lane2 = its mirror or a copy, phases scanned;
(C) mirrored alternation with one extra deep left bounce of depth near kappa every c cycles."""
import sys, os, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from rev import Sched, cyc_len
def mir(c): return [(1-x, w) for x, w in c]
t0 = time.time()
for K in (5, 7):
    m = (K-1)//2; best = (1e9, None)
    for D in (0.05, 0.15, 0.3, 0.45, 0.55, 0.7, 0.85, 0.95):
        for D2 in (0.05, 0.3, 0.55, 0.85):
            c1 = [(0.0, 0), (1.0, 0), (0.0, 0), (D, 0)]
            c2 = [(0.0, 0), (1.0, 0), (1-D2, 0), (1.0, 0)]
            P = max(cyc_len(c1), cyc_len(c2))
            for ph in np.linspace(0, P, 16, endpoint=False):
                v = Sched(c1, c2, ph).mu(K, 60, cap=3*K)
                if v < best[0]: best = (v, ('A', D, D2, round(ph, 3)))
    for h in (0.2, 0.5, 0.8):
        for g in (0.2, 0.5, 0.8):
            c = [(0.0, 0), (1.0, 0), (1-h, 0), (1.0, 0), (0.0, 0), (g, 0), (0.0, 0), (1.0, 0)]
            P = cyc_len(c)
            for c2 in (c, mir(c)):
                for ph in np.linspace(0, P, 16, endpoint=False):
                    v = Sched(c, c2, ph).mu(K, 60, cap=3*K)
                    if v < best[0]: best = (v, ('B', h, g, round(ph, 3)))
    for cyc in (1, 2, 3):
        for D in (0.6, 0.75, 0.9, 0.97):
            c = [(0.0, 0), (1.0, 0)] * cyc + [(0.0, 0), (D, 0)]
            P = cyc_len(c)
            for c2 in (c, mir(c)):
                for ph in np.linspace(0, P, 16, endpoint=False):
                    v = Sched(c, c2, ph).mu(K, 60, cap=3*K)
                    if v < best[0]: best = (v, ('C', cyc, D, round(ph, 3)))
    print(f'K={K} target {m+1}: min {best[0]:.6f} at {best[1]}  ({time.time()-t0:.0f}s)', flush=True)
