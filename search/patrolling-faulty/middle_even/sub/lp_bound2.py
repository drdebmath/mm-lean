"""LP with Theorem F exactly as derived (notes.md section 3), shallow AND deep bounces on both sides.
(F_{a,a'}): 2mu-6+2s >= ((mu+s)/mu) * [ sum over bounce classes of nu * coef_F(D, side; a, a') ]
(M)       : 2mu-5    >= sum_shallow nu*2D + (1-1/mu) sum_deep nu*(2D-1)
support: shallow D <= (mu-2)/2 (Lemma 3'), deep D in [1/2, 1).
Adversary feasible at mu  <=>  the averaged inequalities do not exclude mu."""
import numpy as np, sys, time
from scipy.optimize import linprog

def coefF(D, lvl, lvl_other, mu, s):
    """coefficient of one bounce of depth D on the side whose level is lvl (a for left, a' for right);
    lvl_other = level on the other side (a' for left bounces)."""
    k3 = (mu + s - 1) / (mu + s)
    if D < lvl:                       # invisible: waste inside a turn
        return k3 * 2 * D
    if D < 1 - lvl_other:             # visible at its own side only
        return (2*D - 1) + s / (mu + s)
    # through both levels
    return 2*lvl - 2*s*k3 + k3 * 2 * (D - (1 - lvl_other))

def feasible(mu, step=0.01, amax=0.5):
    Dsh = np.arange(step/2, (mu-2)/2, step)
    Ddp = np.arange(0.5 + step/2, 1.0, step)
    Ds = np.concatenate([Dsh, Ddp]); nD = len(Ds); nsh = len(Dsh)
    A = []; b = []
    grid = np.arange(0.0, amax, step)
    for a in grid:
        for a2 in grid:
            s = a + a2
            fac = (mu + s) / mu
            rowL = np.array([coefF(D, a, a2, mu, s) for D in Ds])
            rowR = np.array([coefF(D, a2, a, mu, s) for D in Ds])
            A.append(fac * np.concatenate([rowL, rowR])); b.append(2*mu - 6 + 2*s)
    m = np.concatenate([2*Dsh, (1 - 1/mu)*(2*Ddp - 1)])
    A.append(np.concatenate([m, m])); b.append(2*mu - 5)
    res = linprog(np.zeros(2*nD), A_ub=np.array(A), b_ub=np.array(b), bounds=[(0, None)]*(2*nD), method='highs')
    return res.status == 0, res, Ds

if __name__ == '__main__':
    t0 = time.process_time()
    step = float(sys.argv[1]) if len(sys.argv) > 1 else 0.01
    lo, hi = 2.5, 3.0
    for _ in range(25):
        mid = (lo + hi) / 2
        ok, res, Ds = feasible(mid, step)
        if ok: hi = mid
        else: lo = mid
    ok, res, Ds = feasible(hi, step)
    x = res.x; nD = len(Ds)
    print('step', step, ': LP bound mu >=', round(lo, 5))
    print('  adversary at mu=%.5f: shallow mass L %.3f R %.3f, deep mass L %.3f R %.3f' % (hi, x[:nD][Ds < 0.5].sum(), x[nD:][Ds < 0.5].sum(), x[:nD][Ds > 0.5].sum(), x[nD:][Ds > 0.5].sum()))
    print('cpu', time.process_time() - t0)
