"""Validity invariants (proof/dispersion-next-rows.md §9.6).
V1: at every node without a settled agent that holds a non-settled agent, the strongest agent
    (by (lv, leader) on eff'd records) is a leader  (=> the branch amaxL = none, settledOf = none
    never holds a leader with a stale port).
V2: every leader L at node v: pin = some q -> q < deg v; pin = none -> port is none or < deg v.
V3: every settled agent at v: last < deg v (when deg v > 0).
V4: no zombie stands with a settled agent whose level is below the zombie's level and no leader
    (such zombies would never move)."""
import random, sys
from sim import rule, init_rec, random_graph, eff
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); bad = {}
for trial in range(trials):
    n = rng.randint(2, 12)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(1, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    for t in range(3000):
        at = {v: [i for i in range(k) if pos[i] == v] for v in adj}
        for v, ags in at.items():
            if not ags: continue
            E = [eff((labels[i], rec[i])) for i in ags]
            if not any(r['mode'] == 'S' for _, r in E):
                top = max(E, key=lambda x: (x[1]['lv'], x[1]['leader']))
                if top[1]['mode'] != 'L': bad.setdefault('V1', (trial, t))
            else:
                s = [r for _, r in E if r['mode'] == 'S'][0]
                if not any(r['mode'] == 'L' for _, r in E) and any(r['mode'] == 'Z' and r['lv'] > s['lv'] for _, r in E):
                    bad.setdefault('V4', (trial, t))
                if len(adj[v]) > 0 and s['last'] >= len(adj[v]): bad.setdefault('V3', (trial, t))
            for i in ags:
                r = rec[i]
                if r['mode'] == 'L':
                    if r['pin'] is not None and r['pin'] >= len(adj[v]): bad.setdefault('V2pin', (trial, t))
                    if r['pin'] is None and r['port'] is not None and r['port'] >= len(adj[v]): bad.setdefault('V2port', (trial, t))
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
print('violations:', bad)
