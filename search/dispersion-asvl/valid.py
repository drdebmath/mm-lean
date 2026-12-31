"""Every move of the Lean rule goes through a valid port (mv < deg of the node)."""
import random, sys
from sim import rule, init_rec, random_graph
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); bad = None
for trial in range(trials):
    n = rng.randint(2, 12)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(1, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    for t in range(3000):
        new = []
        for i in range(k):
            v = pos[i]; deg = len(adj[v])
            def arr(q, v=v):
                return adj[adj[v][q]].index(v) if q < deg else 0
            O = [(labels[j], rec[j]) for j in range(k) if j != i and pos[j] == v]
            r2, mv = rule(deg, arr, (labels[i], rec[i]), O)
            if mv is not None and mv >= deg and bad is None: bad = (trial, t, i, mv, deg)
            new.append(((adj[v][mv] if mv is not None and mv < deg else v), r2))
        pos = [x[0] for x in new]; rec = [x[1] for x in new]
        if len(set(pos)) == k: break
print('invalid move:', bad)
