"""Compare node-level algo.py with gap-level rules.rule_star (+ overrides) on every
tower-free configuration, and simulate phases B and C."""
import sys, itertools
from math import gcd
import algo, explore as X, rules, overrides
from gapkey import key
X.K = 7; algo.K = 7; K = 7

def node_moves_from_gap(nodes, n, E):
    s = sorted(nodes)
    g = [(s[(i + 1) % K] - s[i] - 1) % n for i in range(K)]
    # robot r of the gap word = s[r]?? robot r sits between g[r-1] and g[r]; with
    # g[i] = gap after s[i], robot s[i] sits between g[i-1] and g[i]: so robot r = s[r].
    return g, s

def gap_rule_on_nodes(nodes, n):
    s = sorted(nodes)
    g = tuple((s[(i + 1) % K] - s[i] - 1) % n for i in range(K))
    can = X.canon(g)
    if can in overrides.GAP_OVERRIDES:
        # find a symmetry map from canonical indices to these robots
        for a in range(K):
            for d in (1, -1):
                if tuple(g[(a + d * j) % K] for j in range(K)) == can:
                    out = {}
                    for r, dd in overrides.GAP_OVERRIDES[can]:
                        # canonical gap j = g[a + d j]; canonical robot r between can[r-1], can[r]
                        # actual: between g[a+d(r-1)] and g[a+d r]
                        if d == 1: rob = (a + r) % K; dirn = dd
                        else: rob = (a - r + 1) % K; dirn = -dd
                        out.setdefault(s[rob], set()).add(dirn)
                    return out
    E = rules.rule_star(g)
    out = {}
    for r, d in E: out.setdefault(s[r], set()).add(d)
    return out

def install_overrides():
    def make(can):
        def f(nodes, n, v):
            return gap_rule_on_nodes(nodes, n).get(v, set())
        return f
    for can in overrides.GAP_OVERRIDES: algo.OVERRIDES[can] = make(can)

install_overrides()
for n in map(int, sys.argv[1:]):
    mism = 0; cnt = 0
    for nodes in itertools.combinations(range(n), K):
        if 0 not in nodes: continue
        conf = {v: 1 for v in nodes}
        cnt += 1
        s = sorted(nodes)
        if all((s[0] + j) % n in conf for j in range(K)) or any(all((u + j) % n in conf for j in range(K)) for u in s):
            continue
        A = {v: algo.decide(conf, n, v) for v in nodes}
        A = {v: d for v, d in A.items() if d}
        B = gap_rule_on_nodes(nodes, n)
        if A != B:
            mism += 1
            if mism < 4: print('mismatch', n, nodes, A, B)
    # phases B and C from the block 0..K-1
    conf = {v: 1 for v in range(K)}; visited = set(range(K)); steps = 0
    while True:
        movers = [(v, algo.decide(conf, n, v)) for v in list(conf) if conf[v] > 0]
        movers = [(v, d) for v, d in movers if d]
        if not movers: break
        assert len(movers) == 1, movers
        v, ds = movers[0]; d = min(ds)
        conf[v] -= 1; u = (v + d) % n; conf[u] = conf.get(u, 0) + 1; visited.add(u); steps += 1
        if steps > 10 * n: print('no termination'); break
    print(n, 'configs', cnt, 'mismatches', mism, '| B+C: moves', steps, 'all visited', len(visited) == n)
