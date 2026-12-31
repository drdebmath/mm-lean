"""Positivity of the cofactor R = P / (s (1 - s)) on [0, 1], numerically, for p near pi/2."""
import sympy as sp
from poly import s, p, P
import mpmath as mp
mp.mp.dps = 30
cands = {"upper g=p": p, "lower g=p-s+(2-p)s^2": p - s + (2 - p)*s**2, "g=p-s": p - s}
for name, g in cands.items():
    R = sp.cancel(P(g)/(s*(1 - s)))
    R = sp.expand(R)
    for pv in [sp.Rational(157, 100), sp.pi/2, sp.Rational(1575, 1000), sp.Rational(3, 2), sp.Rational(8, 5)]:
        Rp = sp.Poly(sp.expand(R.subs(p, pv)), s)
        f = sp.lambdify(s, Rp.as_expr(), 'mpmath')
        N = 4000
        vals = [(f(mp.mpf(i)/N), mp.mpf(i)/N) for i in range(N + 1)]
        mn = min(vals)
        print("%-24s p=%-8s min R on [0,1] = %.6g at s=%.4f ; R(0)=%.6g R(1)=%.6g" % (name, str(pv)[:8], float(mn[0]), float(mn[1]), float(vals[0][0]), float(vals[-1][0])))
