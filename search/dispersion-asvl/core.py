"""Core invariant candidates (strength sigma = (lv, leader) of eff'd records).
C1: every settled s at v: a leader of strength sigma(s) stands at v, or the node u = nbr(v, s.last)
    holds a leader or a settled agent of strength >= sigma(s).
C2: every zombie z at v: v holds a leader of strength >= sigma(z), or a settled agent of
    strength >= sigma(z).
C3: every settled s at v: s.last < deg v."""
import random, sys
from sim import rule, init_rec, random_graph, eff
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); bad = {}
sig = lambda r: (r['lv'], r['leader'])
for trial in range(trials):
    n = rng.randint(2, 16)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(1, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    for t in range(3000):
        at = {v: [eff((labels[i], rec[i]))[1] for i in range(k) if pos[i] == v] for v in adj}
        for v, R in at.items():
            for r in R:
                if r['mode'] == 'S':
                    if len(adj[v]) and r['last'] >= len(adj[v]): bad.setdefault('C3', (trial, t)); continue
                    if any(x['mode'] == 'L' and sig(x) == sig(r) for x in R): continue
                    u = adj[v][r['last']]
                    if not any(x['mode'] in 'LS' and sig(x) >= sig(r) for x in at[u]):
                        bad.setdefault('C1', (trial, t, v, u, r, at[u]))
                if r['mode'] == 'Z':
                    if not any(x['mode'] in 'LS' and sig(x) >= sig(r) for x in R):
                        bad.setdefault('C2', (trial, t, v, R))
        new = []
        for i in range(k):
            v = pos[i]; deg = len(adj[v])
            def arr(q, v=v):
                return adj[adj[v][q]].index(v) if q < deg else 0
            O = [(labels[j], rec[j]) for j in range(k) if j != i and pos[j] == v]
            r2, mv = rule(deg, arr, (labels[i], rec[i]), O)
            new.append(((adj[v][mv] if mv is not None and mv < deg else v), r2))
        pos = [x[0] for x in new]; rec = [x[1] for x in new]
        if len(set(pos)) == k: break
print('violations:', {k_: v_ if k_ != 'C1' else v_[:4] for k_, v_ in bad.items()})
