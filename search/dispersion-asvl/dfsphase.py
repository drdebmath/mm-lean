"""Lemma 5 test: the longest stretch of rounds in which a leader stays an *active* leader
(>= 2 agents at its node) of one level, against m' = min(m, k*Delta, k^2)."""
import random, sys
from sim import init_rec, random_graph
from chase import step
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); worst = 0; wc = None
for trial in range(trials):
    n = rng.randint(2, 14)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(1, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    Delta = max(len(adj[v]) for v in adj)
    mp = max(1, min(m, k * Delta, k * k))
    run = {}
    for t in range(4000):
        for i in range(k):
            act = rec[i]['mode'] == 'L' and sum(1 for j in range(k) if pos[j] == pos[i]) >= 2
            key = (i, rec[i]['lv'])
            if act:
                run[key] = run.get(key, 0) + 1
                if run[key] / mp > worst: worst = run[key] / mp; wc = (n, m, k, Delta, run[key])
            else:
                run.pop(key, None)
        pos, rec = step(adj, pos, rec, labels)
        if len(set(pos)) == k: break
print('worst active-same-level stretch / mprime', round(worst, 2), wc)
