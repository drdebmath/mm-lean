# Evacuation of 3 robots, 1 crash fault, on the line: the generalized proportional schedule of
# [Czyzowicz2021NearMajority] Theorem 3.2 ("always moving" idealisation).  Exact rationals.
# For a target x: V_i = first visit of robot i; for each fault set F (empty or one robot),
# S_F = first visit by a robot outside F, E_F = S_F + max_{i not in F} |p_i(S_F) - x|.
# Ratio = max_F E_F / |x|.  Scale invariance x -> -rho x (rho = r^(1/3)) lets x range over [1, rho^2).
import sys
from fractions import Fraction as Fr
def legs(rho, a, q, i, jlo, jhi):
    r = rho**3; s = q*(r-1) - r
    pts = []
    for j in range(jlo, jhi):
        d = rho**(2*i) * (-r)**j
        for p in (d, -a*d, (s-a)*d):
            pts.append(p)
    # times: t at d_{i,j} = (2q-1)|d|
    out = []
    d0 = pts[0]; t = (2*q-1)*abs(d0)
    for k in range(len(pts)-1):
        out.append((t, pts[k], pts[k+1])); t += abs(pts[k+1]-pts[k])
    return out
def first_visit(L, x):
    for t, p, p2 in L:
        lo, hi = min(p, p2), max(p, p2)
        if lo <= x <= hi: return t + abs(x - p)
    return None
def pos(L, T):
    for t, p, p2 in L:
        if t <= T <= t + abs(p2 - p):
            return p + (T - t) * (1 if p2 > p else -1)
    return None
def ratio(rho, a, q, x, J=(-12, 12)):
    Ls = [legs(rho, a, q, i, *J) for i in range(3)]
    V = [first_visit(L, x) for L in Ls]
    best = 0; arg = None
    for F in (None, 0, 1, 2):
        rel = [i for i in range(3) if i != F]
        S = min(V[i] for i in rel)
        E = S + max(abs(pos(Ls[i], S) - x) for i in rel)
        if E / abs(x) > best: best = E / abs(x); arg = F
    return best, arg, V
if __name__ == "__main__":
    rho = Fr(sys.argv[1]); a = Fr(sys.argv[2]); q = Fr(sys.argv[3]); N = int(sys.argv[4])
    r = rho**3
    print("r =", float(r), "RA = 1+2(q+a) =", float(1+2*(q+a)), "RB = 1+2 q rho^2 / a =", float(1+2*q*rho**2/a))
    # candidate x: grid plus every turning point (and just beyond) in [1, rho^2)
    xs = [1 + (rho**2 - 1) * Fr(k, N) for k in range(N)]
    tp = []
    for i in range(3):
        for t, p, p2 in legs(rho, a, q, i, -12, 12):
            for y in (p, p2):
                for m in range(-8, 9):
                    z = y * rho**(2*m)
                    if 1 <= z < rho**2: tp.append(z)
    eps = Fr(1, 10**9)
    xs += tp + [z + eps for z in tp] + [z - eps for z in tp if z - eps >= 1]
    res = sorted(((ratio(rho, a, q, x), x) for x in xs), key=lambda u: -u[0][0])[:8]
    for (R, F, V), x in res:
        print(f"x = {float(x):.6f}  ratio {float(R):.6f}  fault {F}  first visits {[float(v) for v in V]}")
