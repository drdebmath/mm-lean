"""Check the last-pointer invariant of Shintaku et al. 2020, Lemma 6, on the Lean rule:
for every zombie z at a node v with no leader at v, following the `last` ports of the settled
agents from v reaches a node holding a leader of level >= VL(z) within s <= k steps (all nodes on
the way settled).  Reports the worst path length / k and every violation."""
import random, math, sys
from sim import rule, init_rec, random_graph

def step(adj, pos, rec, labels):
    k = len(pos); new = []
    for i in range(k):
        v = pos[i]; deg = len(adj[v])
        def arr(q, v=v):
            u = adj[v][q]; return adj[u].index(v)
        O = [(labels[j], rec[j]) for j in range(k) if j != i and pos[j] == v]
        r2, mv = rule(deg, arr, (labels[i], rec[i]), O)
        new.append(((adj[v][mv] if mv is not None and mv < deg else v), r2))
    return [x[0] for x in new], [x[1] for x in new]

def check(adj, pos, rec, labels):
    k = len(pos); n = len(adj)
    at = {v: [i for i in range(k) if pos[i] == v] for v in adj}
    worst = 0; viol = None
    for i in range(k):
        if rec[i]['mode'] != 'Z': continue
        v = pos[i]
        if any(rec[j]['mode'] == 'L' for j in at[v]): continue
        vl = max(rec[j]['lv'] for j in at[v])
        u = v; s = 0; seen = set()
        while True:
            if any(rec[j]['mode'] == 'L' and rec[j]['lv'] >= vl for j in at[u]):
                break
            sets = [j for j in at[u] if rec[j]['mode'] == 'S']
            if not sets or s > 3 * n:
                viol = (i, v, s, 'unsettled' if not sets else 'long'); break
            u = adj[u][rec[sets[0]]['last']]; s += 1
        if viol: return worst, viol
        worst = max(worst, s / k)
    return worst, None

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
    W = 0; bad = 0
    for trial in range(trials):
        n = rng.randint(3, 12)
        adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
        k = rng.randint(2, n); ell = rng.randint(1, k)
        nodes = rng.sample(range(n), ell)
        pos = [nodes[i % ell] for i in range(k)]
        labels = rng.sample(range(k), k)
        rec = [init_rec() for _ in range(k)]
        for t in range(3000):
            w, viol = check(adj, pos, rec, labels)
            W = max(W, w)
            if viol:
                bad += 1
                if bad <= 3: print('VIOLATION t=%d' % t, viol, 'k=%d n=%d' % (k, n))
                break
            pos, rec = step(adj, pos, rec, labels)
            if len(set(pos)) == k: break
    print('violating runs', bad, 'worst path/k', round(W, 2))
