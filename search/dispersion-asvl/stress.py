import random, math, sys
from sim import run, random_graph
rng = random.Random(int(sys.argv[1]))
trials = int(sys.argv[2])
worst = 0; worstlv = 0; fails = 0
for trial in range(trials):
    n = rng.randint(3, 16)
    kind = rng.choice(['rand', 'complete', 'star', 'path', 'cycle'])
    if kind == 'rand':
        adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    else:
        if kind == 'complete': E = [(u, v) for u in range(n) for v in range(u + 1, n)]
        elif kind == 'star': E = [(0, v) for v in range(1, n)]
        elif kind == 'path': E = [(v, v + 1) for v in range(n - 1)]
        else: E = [(v, (v + 1) % n) for v in range(n)]
        adj = {v: [] for v in range(n)}
        for u, v in E: adj[u].append(v); adj[v].append(u)
        for v in adj: rng.shuffle(adj[v])
        m = len(E)
    k = rng.randint(1, n)
    ell = rng.choice([k, max(1, k - 1), rng.randint(1, k)])
    nodes = rng.sample(range(n), ell)
    starts = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    T, maxlv = run(adj, starts, labels, 20000)
    ellr = len(set(starts))
    Delta = max(len(adj[v]) for v in adj)
    mp = max(1, min(m, k * Delta, k * k))
    if T is None:
        fails += 1; print('FAIL', kind, n, k, ellr, adj, starts, labels); break
    worst = max(worst, T / (mp * (math.log2(ellr) + 1)))
    worstlv = max(worstlv, maxlv - math.log2(ellr))
print('fails', fails, 'worst T/(m\'(log l+1))', round(worst, 2), 'max lv - log2 l', round(worstlv, 2))
