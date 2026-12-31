from fm_check import *
from rev import X, Y, L, R
for h in (0.3, 0.5, 0.7):
    l = X() + R(h) + Y() + L(1 - h) + X() + Y()
    P = 6.0
    W = [waypoints(l, 6, 0.0), waypoints(l, 6, -P + 3.0)]
    for a in (0.01, 0.125, 0.2):
        mu = mu_at(W, P, [a, 1 - a, 0.5])
        print('fam2 h', h, 'a', a, 'mu', round(mu, 6), 'F slack', round(F_slack(W, P, a, a, mu), 6), 'M slack', round(M_slack(W, P, mu), 6))
l = X() + Y(); m = [(0.0, 1.0), (1.0, 1.0)]
W = [waypoints(l, 6, 0.0), waypoints(m, 6, -2.0)]
for a in (0.01, 0.125, 0.2):
    mu = mu_at(W, 2.0, [a, 1 - a])
    print('fam1 a', a, 'mu_a', mu, 'F slack', F_slack(W, 2.0, a, a, mu))
