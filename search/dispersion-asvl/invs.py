"""Test candidate invariants of the Lean rule on random runs.
P1: for every settled agent at v, the neighbour through its `last` holds an agent whose level is
    at least the settled agent's level.
P4: a zombie never stands on an unsettled node without a leader.
P5: at most one leader per node after each round... (no: leaders meet) -- skipped.
P6: a settled agent's level never decreases; a settled agent's (lv, leader) never decreases.
P7: last < deg at every settled node; leader port/pin < deg."""
import random, sys
from sim import rule, init_rec, random_graph
from chase import step

def stronger_eq(a, b):
    return (a['lv'], a['leader']) >= (b['lv'], b['leader'])

rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
bad = {}
for trial in range(trials):
    n = rng.randint(3, 12)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(2, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    for t in range(3000):
        at = {v: [i for i in range(k) if pos[i] == v] for v in adj}
        for i in range(k):
            r = rec[i]; v = pos[i]
            if r['mode'] == 'S':
                if not (r['last'] < len(adj[v])): bad.setdefault('P7', (trial, t))
                else:
                    u = adj[v][r['last']]
                    withL = any(rec[j]['mode'] == 'L' and rec[j]['lv'] == r['lv'] and labels[j] == r['leader'] for j in at[v])
                    if not withL and not any(rec[j]['lv'] >= r['lv'] for j in at[u]): bad.setdefault('P1', (trial, t, i, r, [ (labels[j], rec[j]) for j in at[u]]))
            if r['mode'] == 'Z' and not any(rec[j]['mode'] in 'LS' for j in at[v]):
                bad.setdefault('P4', (trial, t, i))
        old = [dict(r) for r in rec]
        pos2, rec2 = step(adj, pos, rec, labels)
        for i in range(k):
            if old[i]['mode'] == 'S' and not stronger_eq(rec2[i], old[i]): bad.setdefault('P6', (trial, t))
        pos, rec = pos2, rec2
        if len(set(pos)) == k: break
print('violations:', bad)
