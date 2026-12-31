# Case structure of the window |x| in [rho^g, rho^(g+1)), x = sigma * lam * rho^g, with sigma = sign of
# e_g = (-rho)^g ("same") or the opposite ("opp").  Robots named by offset: owner of g+k is robot k mod 3.
# For each lam and each fault (none, robot 0, 1, 2): first reliable visitor, its leg, and the ratio.
from fractions import Fraction as Fr
import sys
rho = Fr(93,49); a = Fr(17,10); q = Fr(7220027,4754200); r = rho**3; s = q*(r-1) - r
C = [Fr(1), -a, s - a]            # sub-turning points, multiples of e_g
TT = [2*q - 1, 2*q + a, 2*q + a + s]   # their times, multiples of rho^g
def legs(k):  # robot k owns g' = k, k+3, ... (and negatives); here g = 0, scale rho^0 = 1
    pts = []
    for gp in range(k - 30, 31, 3):
        e = (-rho)**gp
        for l in range(3): pts.append((TT[l] * rho**gp, C[l] * e, gp, l))
    return [(pts[i][0], pts[i][1], pts[i+1][1], pts[i][2], pts[i][3]) for i in range(len(pts)-1)]
L = [legs(k) for k in range(3)]
def visit(k, x):
    for t, p, p2, gp, l in L[k]:
        if min(p, p2) <= x <= max(p, p2): return t + abs(x - p), (gp, l)
def pos(k, T):
    for t, p, p2, gp, l in L[k]:
        if t <= T <= t + abs(p2 - p): return p + (T - t) * (1 if p2 > p else -1), (gp, l)
def table(sigma, lams):
    for lam in lams:
        x = sigma * lam
        V = [visit(k, x) for k in range(3)]
        row = []
        for F in (None, 0, 1, 2):
            rel = [k for k in range(3) if k != F]
            j = min(rel, key=lambda k: V[k][0]); S = V[j][0]
            arr = {k: S + abs(pos(k, S)[0] - x) for k in rel}
            last = max(arr, key=arr.get)
            row.append(f"F={F}:first{j}{V[j][1]} last{last}@{pos(last,S)[1]} {float(arr[last]/lam):.4f}")
        print(f"lam {float(lam):.4f}", " | ".join(row))
N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
lams = [1 + (rho - 1) * Fr(k, N) for k in range(N)] + [rho - Fr(1, 10**6)]
print("same side (x has the sign of e_g = (-rho)^0 = +1)"); table(1, lams)
print("opposite side"); table(-1, lams)
