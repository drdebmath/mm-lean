"""Arithmetic check of Theorem F on family 2 (mu = 3): per window one L(1-h) and one R(h).
LHS = 2mu - 6 + 2s ; RHS = (mu+s)/mu * sum coef  (coefF from lp_bound2, invisible -> kappa3*2D)."""
import numpy as np
from lp_bound2 import coefF
mu = 3.0; worst = 9
for h in (0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9):
    for a in np.arange(0.0, 0.5, 0.01):
        for a2 in np.arange(0.0, 0.5, 0.01):
            s = a + a2
            rhs = (mu+s)/mu * (coefF(1-h, a, a2, mu, s) + coefF(h, a2, a, mu, s))
            worst = min(worst, 2*mu - 6 + 2*s - rhs)
            if 2*mu - 6 + 2*s - rhs < -1e-12: print('VIOLATION', h, a, a2, 2*mu-6+2*s, rhs)
    # (M): shallow 2D + (1-1/mu) deep (2D-1)
    D = [1-h, h]; m = sum(2*d if d < 0.5 else (1-1/mu)*(2*d-1) for d in D)
    print('h=%.2f  (M): 2mu-5 = %.3f >= %.3f' % (h, 2*mu-5, m))
print('min slack of (F) over grid:', worst)
