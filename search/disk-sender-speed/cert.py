"""Positivity certificate for the cofactor R(s, p) on 0<=s<=1, P0 <= p <= P0+DELTA:
   R(s, P0+e) = sum_i s^i (1-s)^(n-i) * ( kappa_i + sum_{j in pos} c_ij e^j + sum_{j in neg} |c_ij| (DELTA^j - e^j) )
with kappa_i = c_i0 + sum_{neg} c_ij DELTA^j > 0."""
import sympy as sp
from poly import s, p, P
from bern import bernstein_coeffs, cofactor
e = sp.symbols('e')

def certificate(g, P0, DELTA, extra=0):
    R = cofactor(g)
    Re = sp.Poly(sp.expand(R.subs(p, P0 + e)), s)
    n = Re.degree() + extra
    b = bernstein_coeffs(Re, n)
    rows = []
    ok = True
    for i, v in enumerate(b):
        cs = list(reversed(sp.Poly(v, e).all_coeffs())) if v != 0 else [sp.Integer(0)]
        kappa = cs[0]
        pos, neg = {}, {}
        for j, cc in enumerate(cs):
            if j == 0: continue
            if cc > 0: pos[j] = cc
            elif cc < 0:
                neg[j] = -cc
                kappa += cc*DELTA**j
        if kappa <= 0: ok = False
        rows.append((kappa, pos, neg))
    return R, n, rows, ok

if __name__ == "__main__":
    for P0, DELTA in [(sp.Rational(3, 2), sp.Rational(3, 40)), (sp.Rational(25, 16), sp.Rational(1, 80)), (sp.Rational(157, 100), sp.Rational(1, 200))]:
        for name, g in [("upper", p), ("lower", p - s + (2 - p)*s**2)]:
            for extra in [0, 2, 4]:
                R, n, rows, ok = certificate(g, P0, DELTA, extra)
                print("P0=%s DELTA=%s %s n=%d ok=%s min kappa=%.4g" % (P0, DELTA, name, n, ok, float(min(r[0] for r in rows))))
                if ok: break
