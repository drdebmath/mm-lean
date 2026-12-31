"""Structured families in the virtual-robot relaxation, for K = 3, 5, 7.
(1) two back-to-back alternations, lane 2 shifted by phase phi (phi = 1 is the mirror);
(2) the per-point profile of the mirrored alternation, against max(m+1-2b, m+2b);
(3) lanes X, R(h), Y, L(g) against a copy shifted by phi, and against the mirror image."""
import numpy as np
from vev import evaluate, lane_len

alt = [(0.0, 0.0), (1.0, 0.0)]
def xryl(h, g): return [(0.0, 0), (1.0, 0), (1-h, 0), (1.0, 0), (0.0, 0), (g, 0)]
def mirror(l): return [(1-x, w) for x, w in l]

for K in (3, 5, 7):
    m = (K-1)//2
    print(f'== K={K}, target m+1={m+1}')
    ph = np.linspace(0, 2, 41)
    vals = [evaluate(alt, alt, p, K, nb=400)[0] for p in ph]
    i = int(np.argmin(vals))
    print(f'  (1) alternations: min over phase {vals[i]:.6f} at phi={ph[i]:.3f}; '
          f'phases attaining <= m+1+1e-9: {[round(p,2) for p,v in zip(ph,vals) if v<=m+1+1e-9]}')
    r, ab, bs, per = evaluate(alt, mirror(alt), 0.0, K, nb=400, per_b=True)
    pred = np.maximum(m+1-2*np.minimum(bs,1-bs), m+2*np.minimum(bs,1-bs))
    print(f'  (2) mirrored alternation: max {r:.6f}; max |mu_b - max(m+1-2b, m+2b)| = {np.max(np.abs(per-pred)):.2e}')
    best = (1e9, None)
    for h in np.linspace(0.1, 0.9, 9):
        for g in np.linspace(0.1, 0.9, 9):
            l = xryl(h, g); P = lane_len(l)
            for p in np.linspace(0, P, 25, endpoint=False):
                for l2 in (l, mirror(l)):
                    v = evaluate(l, l2, p, K, nb=200)[0]
                    if v < best[0]: best = (v, (round(h,2), round(g,2), round(p,3), l2 is l))
    print(f'  (3) X R(h) Y L(g) pairs: min {best[0]:.6f} at (h, g, phase, copy?) = {best[1]}')
