"""The condition speedSq <= 1 is a quadratic inequality in w = pi/2 - u:
   h^2 w^2 - 2 d h B w + (4 q^2 - 2 d A q) <= 0,
so it holds iff w lies in a window [wm, wp].  Print the window and candidate bounds for w."""
from mpmath import mp, mpf, sin, cos, sqrt, pi
mp.dps = 30
p = pi/2
def data(u):
    s, c = sin(u), cos(u)
    k = (2*s + p)/(1 + s)
    q = c*c*k*k + 4*s*s
    d = sqrt(q)
    h = 2*(p + (2 - p)*s*s/(1 + s))
    A = 4*s*((p - 1) + (2 - p)*s)
    B = 2*c*(4*s*s + (1 - 2*s*s)*k)
    return s, c, k, q, d, h, A, B
def window(u):
    s, c, k, q, d, h, A, B = data(u)
    disc = (d*B)**2 - (4*q*q - 2*d*A*q)
    r = sqrt(disc) if disc >= 0 else None
    return (d*B - r)/h, (d*B + r)/h
if __name__ == "__main__":
    print("%6s %10s %10s %10s | %10s %10s %10s %10s" % ("u", "wm", "w", "wp", "(p)c", "c+(p-1)(1-s)", "c", "p(1-s)"))
    for i in range(0, 41):
        u = p*i/40
        wm, wp = window(u)
        s, c = sin(u), cos(u)
        w = p - u
        print("%6.4f %10.6f %10.6f %10.6f | %10.6f %10.6f %10.6f %10.6f" % (u, wm, w, wp, p*c, c + (p-1)*(1-s), c, p*(1-s)))
