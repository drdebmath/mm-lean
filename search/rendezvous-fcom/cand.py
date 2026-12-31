"""Re-check a CEGIS survivor against stronger adversaries."""
import sys
from fractions import Fraction as Fr
from sim import Model, explore, KEEP
cand = {(0,0):(1,'S'),(0,1):(1,'O'),(1,0):(2,'H'),(1,1):(2,'O'),(2,0):(KEEP,'S'),(2,1):(0,'H')}
if __name__ == '__main__':
    for K, fr, lim in ((4,(Fr(1,2),Fr(1)),20000),(6,(Fr(1,4),Fr(1,2),Fr(1)),40000)):
        ups = [(0.31, A+phi) for A in range(2) for phi in (0.05,0.31,0.5,0.77,0.95)]
        md = Model(2, K=K, fracs=fr, unit_pairs=ups)
        for u in ups:
            r = explore(md, cand, u, limit=lim); print(K, u, r[0], r[1] if r[0]!='bad' else sorted(r[1]))
