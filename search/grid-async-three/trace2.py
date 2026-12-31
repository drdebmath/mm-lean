"""Print a controller-winning play (adversary delaying as long as possible) for a pair instance of confine2.py.
usage: python trace2.py rho a1 a2 b1 b2"""
import sys, itertools
rho = int(sys.argv[1]); hA = (int(sys.argv[2]), int(sys.argv[3])); hB = (int(sys.argv[4]), int(sys.argv[5]))
DIRS = [(-1, 0), (0, 1), (1, 0), (0, -1)]; NAME = {(-1,0):'N',(0,1):'E',(1,0):'S',(0,-1):'W'}
D4 = [((1, 0), (0, 1)), ((0, -1), (1, 0)), ((-1, 0), (0, -1)), ((0, 1), (-1, 0)),
      ((1, 0), (0, -1)), ((-1, 0), (0, 1)), ((0, 1), (1, 0)), ((0, -1), (-1, 0))]
def act(g, v): return (g[0][0] * v[0] + g[0][1] * v[1], g[1][0] * v[0] + g[1][1] * v[1])
def inside(p): return p[0] >= 0 and p[1] >= 0
def md(p, q): return abs(p[0] - q[0]) + abs(p[1] - q[1])
homes = [hA, hB]; k = 2
balls = [[(h[0] + a, h[1] + b) for a in range(-rho, rho + 1) for b in range(-rho, rho + 1) if abs(a) + abs(b) <= rho and inside((h[0] + a, h[1] + b))] for h in homes]
states = [(ps, t) for ps in itertools.product(*balls) for t in range(k)]
SUC = {}
for ps, t in states:
    p = ps[t]; cont = {}
    for v in DIRS:
        q = (p[0] + v[0], p[1] + v[1]); cont[v] = 'wall' if not inside(q) else frozenset(j for j in range(k) if j != t and ps[j] == q)
    G = [g for g in D4 if all(cont[act(g, v)] == cont[v] for v in DIRS)]
    opts = [('stay', [(ps, (t + 1) % k)])]
    for v in DIRS:
        if cont[v] == 'wall': continue
        outs = []
        for w in {act(g, v) for g in G}:
            q = list(ps); q[t] = (p[0] + w[0], p[1] + w[1]); q = tuple(q)
            outs.append('X' if md(q[t], homes[t]) > rho else (q, (t + 1) % k))
        opts.append((NAME[v], outs))
    SUC[(ps, t)] = opts
rank = {}; r = 0
while True:
    r += 1; new = {}
    for s in states:
        if s in rank: continue
        for nm, outs in SUC[s]:
            if all(o == 'X' or o in rank for o in outs): new[s] = r; break
    if not new: break
    rank.update(new)
s = ((hA, hB), 0)
print('start', s, 'rank', rank.get(s))
while s != 'X' and s in rank:
    best = None
    for nm, outs in SUC[s]:
        if all(o == 'X' or o in rank for o in outs):
            m = max(0 if o == 'X' else rank[o] for o in outs)
            if best is None or m < best[0]: best = (m, nm, outs)
    m, nm, outs = best
    nxt = max(outs, key=lambda o: 0 if o == 'X' else rank[o])
    print('robot', 'AB'[s[1]], 'at', s[0][s[1]], 'requests', nm, '-> options', [o if o == 'X' else o[0] for o in outs])
    s = nxt
print('escape')
