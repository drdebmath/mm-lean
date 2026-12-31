"""SSYNC model check of a phase-A rule on gap words: from every tower-free configuration,
every execution must reach the block without towers.  usage: python mc.py K n1 n2 ... """
import sys, itertools
from math import gcd

def comps(N, K):
    if K == 1: yield (N,); return
    for a in range(N + 1):
        for r in comps(N - a, K - 1): yield (a,) + r

def ssync_succ(E, g, K):
    from explore import apply
    byr = {}
    for r, d in E: byr.setdefault(r, []).append(d)
    robots = sorted(byr)
    out = []
    for m in range(1, len(robots) + 1):
        for sub in itertools.combinations(robots, m):
            for dirs in itertools.product(*[byr[r] for r in sub]):
                mvs = list(zip(sub, dirs))
                h = apply(g, mvs)
                out.append((mvs, h))
    return out

def check(rule, K, n, verbose=True):
    import explore as X
    X.K = K
    N = n - K
    states = set(X.canon(g) for g in comps(N, K))
    graph = {}
    bad = []
    for g in states:
        if X.is_block(g): continue
        E = rule(g)
        if not E: bad.append(('deadlock', g)); continue
        succ = set()
        for mvs, h in ssync_succ(E, g, K):
            if h is None: bad.append(('tower', g, mvs)); continue
            succ.add(X.canon(h))
        graph[g] = succ
    # cycle detection among non-block states
    color = {}
    sys.setrecursionlimit(100000)
    cyc = []
    def dfs(u, stack):
        color[u] = 1; stack.append(u)
        for v in graph.get(u, ()):
            if v not in graph: continue
            if color.get(v) == 1:
                cyc.append(stack[stack.index(v):] + [v]); return True
            if color.get(v) is None and dfs(v, stack): return True
        stack.pop(); color[u] = 2; return False
    for u in graph:
        if color.get(u) is None:
            if dfs(u, []): break
    return len(states), bad, cyc

if __name__ == '__main__':
    import explore as X
    K = int(sys.argv[1])
    X.K = K
    for n in map(int, sys.argv[2:]):
        ns, bad, cyc = check(X.lexmax_movers, K, n)
        print(n, ns, 'bad', len(bad), bad[:3], 'cycle', cyc[:1])
