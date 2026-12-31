"""Emit the Lean text of the two positivity certificates (base point p = 3/2 + e, 0 <= e <= 3/40)."""
import sympy as sp
from functools import reduce
from poly import s, p, P
from cert import certificate, e
P0, DELTA = sp.Rational(3, 2), sp.Rational(3, 40)

def lean_num(q):
    q = sp.Rational(q)
    return str(q.p) if q.q == 1 else "(%d / %d)" % (q.p, q.q)

def emit(name, g):
    R, n, rows, ok = certificate(g, P0, DELTA)
    assert ok
    # common denominator
    dens = []
    for kappa, pos, neg in rows:
        dens.append(sp.Rational(kappa).q)
        dens += [sp.Rational(v).q for v in pos.values()] + [sp.Rational(v).q for v in neg.values()]
    den = reduce(sp.ilcm, dens, 1)
    used_z = sorted({j for _, _, neg in rows for j in neg})
    zs = " ".join("z%d" % j for j in used_z)
    lines = []
    for i, (kappa, pos, neg) in enumerate(rows):
        terms = [lean_num(kappa*den)]
        for j in sorted(pos):
            terms.append("%s * e ^ %d" % (lean_num(pos[j]*den), j))
        for j in sorted(neg):
            terms.append("%s * z%d" % (lean_num(neg[j]*den), j))
        lines.append("    s ^ %d * t ^ %d * (%s)" % (i, n - i, " + ".join(terms)))
    body = " +\n".join(lines)
    # sanity: the certificate equals den * R(s, P0 + e) with t = 1 - s, z_j = DELTA^j - e^j
    t = sp.symbols('t')
    zsym = {j: sp.symbols('z%d' % j) for j in used_z}
    expr = 0
    for i, (kappa, pos, neg) in enumerate(rows):
        expr += s**i*t**(n - i)*(kappa*den + sum(pos[j]*den*e**j for j in pos) + sum(neg[j]*den*zsym[j] for j in neg))
    sub = {t: 1 - s}
    sub.update({zsym[j]: DELTA**j - e**j for j in used_z})
    assert sp.expand(expr.subs(sub) - den*R.subs(p, P0 + e)) == 0
    return n, den, used_z, body

if __name__ == "__main__":
    for name, g in [("Upper", p), ("Lower", p - s + (2 - p)*s**2)]:
        n, den, used_z, body = emit(name, g)
        print("-- %s: Bernstein degree %d, scale %d, z used: %s" % (name, n, den, used_z))
        print(body)
        print()
