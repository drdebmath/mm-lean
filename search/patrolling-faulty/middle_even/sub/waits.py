from common import *
def mirror(l): return [(1-x, w) for x, w in l]
for w in (0.05, 0.1, 0.2):
    A = [(0.0, w), (1.0, 0.0)]
    P = lane_len(A)
    best = min((evaluate(A, mirror(A), ph, 5, nb=300)[0], ph) for ph in np.linspace(0, P, 161, endpoint=False))
    r, ab, bs, out = evaluate(A, mirror(A), best[1], 5, nb=300, per_b=True)
    prof = ' '.join('%.2f:%.3f' % (bs[np.argmin(abs(bs-b))], out[np.argmin(abs(bs-b))]) for b in (0.01, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99))
    print('bottom waits w=%.2f P=%.2f best mu=%.4f phase=%.3f | %s' % (w, P, best[0], best[1], prof))
    A2 = [(0.0, w/2), (1.0, w/2)]
    best = min((evaluate(A2, mirror(A2), ph, 5, nb=300)[0], ph) for ph in np.linspace(0, P, 161, endpoint=False))
    print('   both-end waits w/2 each: best mu=%.4f phase=%.3f' % best)
