"""Print a fair non-gathering lasso of a variant of NS-FCOM-6-color (exact arithmetic)."""
import sys
from collections import deque
from fractions import Fraction as Fr
import ns_fcom6_replay as N
import alg5_replay as A

def graph(d0, sc):
    s0 = ((Fr(0), d0), ('I', 'I'), (('idle',), ('idle',)))
    idx = {s0: 0}; states = [s0]; adj = []; i = 0
    while i < len(states):
        es = []
        for e, t in N.succ(states[i], sc):
            if t not in idx: idx[t] = len(states); states.append(t)
            es.append((e, idx[t]))
        adj.append(es); i += 1
    return states, adj

def lasso(d0, sc):
    states, adj = graph(d0, sc)
    comp = A.tarjan(len(states), adj)
    arr = {}
    for v, es in enumerate(adj):
        for e, w in es:
            if comp[w] == comp[v] and e[0] == 'arrive': arr.setdefault(comp[v], set()).add(e[1])
    v0 = next(v for v, s in enumerate(states) if arr.get(comp[v]) == {0, 1} and s[0][0] != s[0][1])
    c = comp[v0]
    def bfs(src, goal, inC):
        prev = {src: None}; dq = deque([src])
        while dq:
            v = dq.popleft()
            for e, w in adj[v]:
                if inC and comp[w] != c: continue
                if w not in prev:
                    prev[w] = (v, e); dq.append(w)
                    if goal(v, e, w):
                        out = []; t = w
                        while prev[t] is not None:
                            u, ee = prev[t]; out.append((ee, t)); t = u
                        return out[::-1]
        return []
    pre = bfs(0, lambda v, e, w: w == v0, False) if v0 else []
    cyc = []; cur = v0
    for want in (0, 1):
        p = bfs(cur, lambda v, e, w, want=want: e == ('arrive', want), True); cyc += p; cur = p[-1][1]
    if cur != v0: cyc += bfs(cur, lambda v, e, w: w == v0, True)
    show = lambda e, t: print(f'  {str(e):16s} pos=({states[t][0][0]}, {states[t][0][1]}) col={states[t][1]} ph={states[t][2]}')
    print('prefix:'); [show(e, t) for e, t in pre]
    print('cycle:'); [show(e, t) for e, t in cyc]
