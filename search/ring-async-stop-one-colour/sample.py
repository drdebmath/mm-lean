"""Survival rates of random stay-free tables through the ring cascade (timing sanity only)."""
import random, time, sys
from proto import views, winning_starts
random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 7)
k = int(sys.argv[1]); R = int(sys.argv[2]); ns = list(range(k + 1, k + 6))
vs = views(k); surv = [0] * len(ns); t0 = time.time()
for _ in range(R):
    T = {v: random.choice('NE' if v[0] == v[2] else 'NSB') for v in vs}
    for i, n in enumerate(ns):
        if not winning_starts(T, n, k): break
        surv[i] += 1
print('k=%d R=%d survivors after n=%s: %s  time %.2fs (%.2f ms/table)' % (k, R, ns, surv, time.time() - t0, 1000 * (time.time() - t0) / R))
