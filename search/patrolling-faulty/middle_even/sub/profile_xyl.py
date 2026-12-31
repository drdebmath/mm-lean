from common import *
def mirror(l): return [(1-x, w) for x, w in l]
for D in (0.04, 0.1):
    l = [(0.0,0),(1.0,0),(0.0,0),(D,0)]
    P = lane_len(l)
    best = (9, None)
    for ph in np.linspace(0, P, 401, endpoint=False):
        v, ab = evaluate(l, mirror(l), ph, 5, nb=200)
        if v < best[0]: best = (v, ph, ab)
    v, ph, ab = best
    r, ab, bs, out = evaluate(l, mirror(l), ph, 5, nb=400, per_b=True)
    print('D', D, 'P', P, 'best phase', round(ph,4), 'mu', round(r,4), 'worst b', round(ab,4))
    for b in (0.01, D-0.005, D+0.005, 2*D, 0.25, 0.45, 0.5, 0.55, 0.75, 1-2*D, 1-D-0.005, 1-D+0.005, 0.99):
        i = np.argmin(abs(bs-b)); print('   b=%.3f mu_b=%.4f' % (bs[i], out[i]))
