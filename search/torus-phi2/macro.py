"""Plane analysis of a rule table: from a start configuration, explore all
adversary branches on Z^2 (configurations up to translation), stopping a branch
when its diameter reaches DSTOP.  Reports: collisions, cycles among bounded
configurations (with drift), and the exit configurations."""
import sys, itertools
from pyverify import load, options
from common import SLOTS, view

def norm(cfg):
    mx = min(cfg); return tuple(sorted((x - mx[0], y - mx[1]) for x, y in cfg)), mx

def diam(cfg):
    return max(abs(a[0]-b[0]) + abs(a[1]-b[1]) for a in cfg for b in cfg)

def step(T, cfg):
    s = set(cfg); rb = sorted(cfg)
    opts = [options(T, view(s, p)) for p in rb]
    if any(o is None for o in opts):
        return None
    out = set()
    for ch in itertools.product(*opts):
        dst = [(p[0]+d[0], p[1]+d[1]) for p, d in zip(rb, ch)]
        if len(set(dst)) < len(dst): return 'collision'
        for i in range(4):
            for j in range(4):
                if i != j and dst[i] == rb[j] and dst[j] == rb[i]: return 'swap'
        out.add(tuple(dst))
    return out

def explore(T, start, DSTOP, is_exit=None):
    s0, _ = norm(start)
    seen = {s0}; st = [s0]; edges = {}; exits = set()
    while st:
        s = st.pop()
        if (is_exit(s) if is_exit else diam(s) >= DSTOP) or diam(s) >= 3 * DSTOP:
            exits.add(s); continue
        r = step(T, s)
        if r is None or isinstance(r, str):
            return ('FAIL', r, s)
        edges[s] = []
        for t in r:
            n, off = norm(t)
            edges[s].append((n, off))
            if n not in seen:
                seen.add(n); st.append(n)
    return ('OK', edges, exits)

if __name__ == '__main__':
    T = load(sys.argv[1]); xs = list(map(int, sys.argv[2].split()))
    D = int(sys.argv[3])
    res = explore(T, [(xs[i], xs[i+1]) for i in range(0, 8, 2)], D)
    if res[0] == 'FAIL': print(res); sys.exit()
    _, edges, exits = res
    # cycles among bounded configurations
    import collections
    idx = {s: i for i, s in enumerate(edges)}
    # Tarjan-free: check acyclicity by Kahn on bounded part
    indeg = collections.Counter()
    for s in edges:
        for t, _ in edges[s]:
            if t in edges: indeg[t] += 1
    q = [s for s in edges if indeg[s] == 0]; n = 0
    while q:
        s = q.pop(); n += 1
        for t, _ in edges[s]:
            if t in edges:
                indeg[t] -= 1
                if indeg[t] == 0: q.append(t)
    print('bounded configs', len(edges), 'acyclic' if n == len(edges) else 'HAS CYCLES (%d in cycles)' % (len(edges) - n))
    print('exits', len(exits))
    for e in sorted(exits): print('  ', e)
