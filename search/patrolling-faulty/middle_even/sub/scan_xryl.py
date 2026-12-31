import time
from common import *
t0 = time.process_time()
def xryl(h, g): return [(0.0, 0), (1.0, 0), (1-h, 0), (1.0, 0), (0.0, 0), (g, 0)]
def mirror(l): return [(1-x, w) for x, w in l]
best = (9, None)
for D in (0.01, 0.02, 0.04, 0.06, 0.08, 0.1, 0.15):
    for D2 in (0.0, D):
        l = xryl(D2, D) if D2 > 0 else [(0.0,0),(1.0,0),(0.0,0),(D,0)]
        P = lane_len(l)
        res = []
        for ph in np.linspace(0, P, 121, endpoint=False):
            for l2 in (l, mirror(l)):
                v = evaluate(l, l2, ph, 5, nb=200)[0]
                res.append((v, ph, l2 is l))
        res.sort()
        print('D=%.2f top=%.2f P=%.3f best %.4f at phase %.3f copy=%s' % (D, D2, P, res[0][0], res[0][1], res[0][2]))
        best = min(best, (res[0][0], (D, D2, res[0][1])))
print(best, 'cpu', time.process_time() - t0)
