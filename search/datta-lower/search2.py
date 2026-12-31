"""Faster lazy enumeration (see search.py for the semantics).  Failure is detected on the
partially explored graph: a cycle up to rotation/reflection among expanded configurations
(the replay principle: the rules commute with the symmetries of the ring), or a terminal
configuration reachable while some node is never occupied."""
import itertools, sys
from search import MIRROR, canon, get, Need, succs, options, starts
sys.setrecursionlimit(100000)

def cform(n, c):
    reps = []
    for s in range(n):
        rot = tuple(c[(i + s) % n] for i in range(n))
        reps.append(rot); reps.append(tuple(reversed(rot)))
    return min(reps)

def failing(n, start, graph):
    # graph: expanded actual configs -> list of succs or None (terminal)
    cf = {}
    def C(c):
        if c not in cf:
            cf[c] = cform(n, c)
        return cf[c]
    q = {}
    for c, s in graph.items():
        if s is None:
            continue
        q.setdefault(C(c), set()).update(C(d) for d in s)
    color = {}
    def dfs(u):
        color[u] = 1
        for w in q.get(u, ()):
            if color.get(w) == 1:
                return True
            if w not in color and dfs(w):
                return True
        color[u] = 2
        return False
    for u in list(q):
        if u not in color and dfs(u):
            return True
    for x in range(n):
        if start[x]:
            continue
        st = [start]; sn = {start}
        while st:
            c = st.pop()
            if c not in graph:
                continue
            if graph[c] is None:
                return True
            for d in graph[c]:
                if d[x] == 0 and d not in sn:
                    sn.add(d); st.append(d)
    return False

def explore(n, start, rules):
    graph = {}
    stack = [start]; seen = {start}
    while stack:
        c = stack.pop()
        try:
            s = succs(n, c, rules)
        except Need as e:
            return graph, e.v
        graph[c] = s
        for d in s or []:
            if d not in seen:
                seen.add(d); stack.append(d)
    return graph, None

def solve(n, start, rules, out, stats):
    stats[0] += 1
    graph, need = explore(n, start, rules)
    if failing(n, start, graph):
        return
    if need is None:
        out.append(dict(rules)); return
    for a in options(need):
        r2 = dict(rules); r2[need] = a
        solve(n, start, r2, out, stats)

if __name__ == '__main__':
    import time
    k = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        t0 = time.time(); tot = 0
        for st in starts(n, k):
            out = []; stats = [0]
            solve(n, st, {}, out, stats)
            tot += len(out)
            print(n, ''.join(map(str, st)), 'solvers', len(out), 'nodes', stats[0], round(time.time() - t0, 1), flush=True)
            for r in out[:3]:
                print('  SOLVER', sorted(r.items()), flush=True)
        print('k', k, 'n', n, 'solvers', tot, flush=True)
