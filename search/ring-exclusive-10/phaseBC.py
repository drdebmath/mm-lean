"""Phases B and C from the block, for K in {5,7,9}, both directions of the phase-B move:
termination with every node visited (fix F1 of the referee)."""
import algo
from math import gcd
for K in (5, 7, 9):
    algo.K = K
    for n in range(K + 3, 60):
        if gcd(n, K) != 1: continue
        for first in (1, -1):
            conf = {v: 1 for v in range(K)}; visited = set(range(K)); steps = 0
            while True:
                mv = [(v, d) for v in list(conf) if conf[v] > 0 for d in [algo.decide(conf, n, v)] if d]
                if not mv: break
                assert len(mv) == 1, (K, n, mv)
                v, ds = mv[0]; d = first if len(ds) == 2 else next(iter(ds))
                conf[v] -= 1; u = (v + d) % n; conf[u] = conf.get(u, 0) + 1; visited.add(u); steps += 1
                assert steps < 10 * n
            assert len(visited) == n, (K, n, first)
    print('K', K, 'phases B+C ok for all n <', 60)
