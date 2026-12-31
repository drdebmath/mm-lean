# Rational parameters for Theorem 3.2: rho = r^(1/3) rational, q by (3.18) (exact alignment),
# a rational; minimise max(RA, RB) = max(1 + 2(q + a), 1 + 2 q rho^2 / a).
from fractions import Fraction as Fr
best = []
for den in range(1, 60):
    for num in range(int(1.88*den), int(1.92*den) + 2):
        rho = Fr(num, den); r = rho**3
        if not (1.88 < rho < 1.92): continue
        for ad in (10, 20, 50, 100):
            for an in range(int(1.65*ad), int(1.75*ad) + 1):
                a = Fr(an, ad)
                q = (r + 1 - a) / (r + 1 - 2*rho)
                R = max(1 + 2*(q + a), 1 + 2*q*rho**2/a)
                best.append((R, rho, a, q))
best.sort()
for R, rho, a, q in best[:8]:
    print(float(R), rho, a, q, float(q), "r =", float(rho**3), "conds: a>=1/rho", a >= 1/rho, "a<=rho", a <= rho)
