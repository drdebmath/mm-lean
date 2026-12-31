"""Symbolic reduction.  With s = sin u, c = cos u, p = pi/2, w = pi/2 - u and the bound
w = c*g(s) substituted, speedSq <= 1 becomes
   L <= 2*sqrt(q1*(1+s))*M,
   L = h1^2 (1-s^2) g^2 + q1^2,   M = s*A1*q1 + g*h1*(1-s)*B3.
P = 4 q1 (1+s) M^2 - L^2 must be >= 0."""
import sympy as sp
s, p = sp.symbols('s p')
q1 = (1 - s)*(2*s + p)**2 + 4*s**2*(1 + s)
h1 = p*(1 + s) + (2 - p)*s**2
A1 = (p - 1) + (2 - p)*s
B3 = p + 2*s + (4 - 2*p)*s**2
def P(g):
    L = h1**2*(1 - s**2)*g**2 + q1**2
    M = s*A1*q1 + g*h1*(1 - s)*B3
    return sp.expand(4*q1*(1 + s)*M**2 - L**2)
if __name__ == "__main__":
    for name, g in [("upper g=p", p), ("lower g=p-s+(2-p)s^2", p - s + (2 - p)*s**2), ("g=p-s", p - s), ("g=1", sp.Integer(1))]:
        Pg = P(g)
        f = sp.factor(Pg)
        print("==", name)
        print(" degree in s:", sp.degree(Pg, s), " degree in p:", sp.degree(Pg, p))
        fl = sp.factor_list(Pg)
        print(" factors:", [(sp.degree(fa, s), sp.degree(fa, p), mult) if sp.degree(fa, s) > 2 else (fa, mult) for fa, mult in fl[1]], "const", fl[0])
