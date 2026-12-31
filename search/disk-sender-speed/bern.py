"""Bernstein form in s (on [0,1]) of the cofactor R(s, p), with p = p0 + e, 0 <= e <= delta.
Reports the sign pattern of the coefficients c_ij of  s^i (1-s)^(n-i) e^j."""
import sympy as sp
from poly import s, p, P
e = sp.symbols('e')
P0 = sp.Rational(157, 100)

def bernstein_coeffs(poly_s, n):
    """poly_s: sympy Poly in s (coeffs may contain e).  Return list b_0..b_n with
    poly = sum_i b_i s^i (1-s)^(n-i)."""
    a = [poly_s.coeff_monomial(s**j) for j in range(n + 1)]
    # s^j = s^j (s + (1-s))^(n-j) = sum_{i>=j} C(n-j, i-j) s^i (1-s)^(n-i)
    b = [0]*(n + 1)
    for j in range(n + 1):
        if a[j] == 0: continue
        for i in range(j, n + 1):
            b[i] += a[j]*sp.binomial(n - j, i - j)
    return [sp.expand(v) for v in b]

def cofactor(g):
    return sp.expand(sp.cancel(P(g)/(s*(1 - s))))

if __name__ == "__main__":
    for name, g in [("upper", p), ("lower", p - s + (2 - p)*s**2)]:
        R = cofactor(g)
        Re = sp.Poly(sp.expand(R.subs(p, P0 + e)), s)
        n0 = Re.degree()
        for n in [n0, n0 + 2, n0 + 6]:
            b = bernstein_coeffs(Re, n)
            neg0 = [i for i, v in enumerate(b) if sp.Poly(v, e).coeff_monomial(1) <= 0]
            negany = [(i, j) for i, v in enumerate(b) for j, cc in enumerate(reversed(sp.Poly(v, e).all_coeffs())) if cc < 0]
            mn = min(sp.Poly(v, e).coeff_monomial(1) for v in b)
            print(name, "degree", n0, "Bernstein degree", n, ": constant terms <= 0 at i =", neg0, "; min const = %.4g" % float(mn), "; negative (i,j):", negany[:40], len(negany))
