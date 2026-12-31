"""Dual certificate for the LP of lp_bound2.py: weights on (F_{a,a'}) and (M).
Also: the one-sided variant (no shallow right bounces)."""
import numpy as np, sys, time
from scipy.optimize import linprog
from lp_bound2 import coefF

def build(mu, step, amax=0.5, onesided=False):
    Dsh = np.arange(step/2, (mu-2)/2, step); Ddp = np.arange(0.5 + step/2, 1.0, step)
    Ds = np.concatenate([Dsh, Ddp]); nD = len(Ds)
    grid = np.arange(0.0, amax, step); rows = []; rhs = []; labels = []
    for a in grid:
        for a2 in grid:
            s = a + a2; fac = (mu + s)/mu
            rL = [coefF(D, a, a2, mu, s) for D in Ds]; rR = [coefF(D, a2, a, mu, s) for D in Ds]
            rows.append(fac*np.array(rL + rR)); rhs.append(2*mu - 6 + 2*s); labels.append(('F', a, a2))
    m = np.concatenate([2*Dsh, (1-1/mu)*(2*Ddp-1)])
    rows.append(np.concatenate([m, m])); rhs.append(2*mu - 5); labels.append(('M',))
    A = np.array(rows); b = np.array(rhs)
    bounds = [(0, None)]*(2*nD)
    if onesided:
        for j in range(nD, 2*nD):
            if Ds[j-nD] < 0.5: bounds[j] = (0, 0)
    return A, b, bounds, labels, Ds

def bisect(step, onesided=False):
    lo, hi = 2.5, 3.0
    for _ in range(22):
        mid = (lo+hi)/2
        A, b, bounds, labels, Ds = build(mid, step, onesided=onesided)
        r = linprog(np.zeros(A.shape[1]), A_ub=A, b_ub=b, bounds=bounds, method='highs')
        if r.status == 0: hi = mid
        else: lo = mid
    return lo, hi

t0 = time.process_time()
print('one-sided (no shallow right bounces) LP bound:', bisect(0.02, onesided=True))
# dual at mu slightly below the two-sided bound: maximize nothing; find y>=0 with y^T A >= 0 and y^T b < 0
mu = 2.62
A, b, bounds, labels, Ds = build(mu, 0.02)
# Farkas: find y >= 0, A^T y >= 0, b^T y = -1
res = linprog(np.zeros(len(b)), A_ub=-A.T, b_ub=np.zeros(A.shape[1]), A_eq=b.reshape(1,-1), b_eq=[-1.0],
              bounds=[(0, None)]*len(b), method='highs')
print('Farkas status', res.status)
y = res.x
top = sorted([(y[i], labels[i]) for i in range(len(y)) if y[i] > 1e-6], reverse=True)
print('number of active dual weights', len(top))
for w, lab in top[:25]: print('  %.4f' % w, lab)
print('cpu', time.process_time() - t0)
