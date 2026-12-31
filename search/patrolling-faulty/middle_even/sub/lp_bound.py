"""LP: the smallest mu for which an 'adversary' distribution of shallow bounce depths
(nu_L, nu_R per window) satisfies the averaged inequalities
 (F_{a,a'})  mu/(mu+s) * (2mu - 6 + 2s) >= sum_{vis} nu (2D-1) + kappa3 * sum_{inv} nu 2D,  s = a + a'
 (M)         sum nu 2D <= 2mu - 5
 support     D <= (mu - 2)/2   (Lemma 3')
If infeasible for mu, then every schedule has mu_true >= mu (given the inequalities)."""
import numpy as np, time
from scipy.optimize import linprog

def feasible(mu, step=0.01, amax=0.5, kappa_mode='exact'):
    Dmax = (mu - 2) / 2
    Ds = np.arange(step/2, Dmax, step)
    n = len(Ds)
    A = []; b = []
    grid = np.arange(0.0, amax, step)
    for a in grid:
        for a2 in grid:
            s = a + a2
            k3 = (mu - 1 + s) / (mu + s) if kappa_mode == 'exact' else 0.0
            row = np.zeros(2*n)
            visL = Ds >= a; visR = Ds >= a2
            row[:n] = np.where(visL, 2*Ds - 1, k3 * 2*Ds)
            row[n:] = np.where(visR, 2*Ds - 1, k3 * 2*Ds)
            A.append(row); b.append(mu/(mu+s) * (2*mu - 6 + 2*s))
    row = np.concatenate([2*Ds, 2*Ds]); A.append(row); b.append(2*mu - 5)
    res = linprog(np.zeros(2*n), A_ub=np.array(A), b_ub=np.array(b), bounds=[(0, None)]*(2*n), method='highs')
    return res.status == 0, res

t0 = time.process_time()
for mode in ('exact', 'zero'):
    lo, hi = 2.5, 3.0
    for _ in range(30):
        mid = (lo + hi) / 2
        ok, res = feasible(mid, kappa_mode=mode)
        if ok: hi = mid      # adversary feasible at mid: bound is below mid
        else: lo = mid
    ok, res = feasible(hi, kappa_mode=mode)
    x = res.x; n = len(x)//2
    Ds = np.arange(0.005, (hi-2)/2, 0.01)
    print('kappa', mode, ': LP bound mu >=', round(lo, 4), ' adversary support L:', [(round(d,3), round(v,3)) for d, v in zip(Ds, x[:n]) if v > 1e-6][:12], ' R:', [(round(d,3), round(v,3)) for d, v in zip(Ds, x[n:]) if v > 1e-6][:12])
print('cpu', time.process_time() - t0)

