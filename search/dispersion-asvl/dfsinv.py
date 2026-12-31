"""DFS invariant of one leader at one level (proof/dispersion-next-rows.md §9.8).
D1: at every round t with t % 4 == 0 where leader L stands with >= 2 agents and a settled minion
    (same lv, leader = lab L), that minion's last equals portOf(L).
D2: within one (leader, level) regime, every (node, port) pair is used for a forward move
    (slot-0 move by the group of L) at most once."""
import random, sys
from sim import rule, init_rec, random_graph, eff, portOf
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); bad = {}
for trial in range(trials):
    n = rng.randint(2, 13)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(1, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    used = {}
    for t in range(3000):
        at = {v: [i for i in range(k) if pos[i] == v] for v in adj}
        moves = []
        for i in range(k):
            v = pos[i]; deg = len(adj[v])
            def arr(q, v=v):
                return adj[adj[v][q]].index(v) if q < deg else 0
            O = [(labels[j], rec[j]) for j in range(k) if j != i and pos[j] == v]
            r2, mv = rule(deg, arr, (labels[i], rec[i]), O)
            moves.append((r2, mv))
        for i in range(k):
            r = rec[i]
            if r['mode'] == 'L' and len(at[pos[i]]) >= 2 and moves[i][0]['mode'] == 'L' and moves[i][0]['lv'] == r['lv']:
                S = [j for j in at[pos[i]] if rec[j]['mode'] == 'S']
                if S and rec[S[0]]['lv'] == r['lv'] and rec[S[0]]['leader'] == labels[i] and t % 4 == 0:
                    if rec[S[0]]['last'] != portOf(r): bad.setdefault('D1', (trial, t))
                mv = moves[i][1]
                if mv is not None and t % 4 == 0 and S and rec[S[0]]['last'] == portOf(r):
                    key = (i, r['lv'], pos[i], mv)
                    if key in used: bad.setdefault('D2', (trial, t, key))
                    used[key] = t
        pos = [adj[pos[i]][moves[i][1]] if moves[i][1] is not None else pos[i] for i in range(k)]
        rec = [x[0] for x in moves]
        if len(set(pos)) == k: break
print('violations:', bad)
