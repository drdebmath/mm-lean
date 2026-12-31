"""Exhaustive check: three oblivious robots (one colour), visibility 1, ring of n nodes,
no chirality, strong multiplicity, SSYNC. For each algorithm and each initial configuration,
does the adversary have a fair execution in which some node is visited only finitely often?"""
import itertools, sys
from functools import lru_cache

# canonical views: (own, a, b) with a <= b; own>=1
VIEWS = [(o,a,b) for o in (1,2,3) for a in range(4) for b in range(4)
         if a <= b and o+a+b <= 3]
# options: 'S' stay, 'A' toward the side showing a, 'B' toward side showing b; for a==b only S or M
def options(v):
    o,a,b = v
    return ['S','M'] if a == b else ['S','A','B']

ALGOS = [dict(zip(VIEWS, ch)) for ch in itertools.product(*[options(v) for v in VIEWS])]

def moves(alg, n, pos, r):
    """possible destinations of robot r (positions tuple)"""
    x = pos[r]
    cnt = lambda y: sum(1 for p in pos if p == y % n)
    o, l, rt = cnt(x), cnt(x-1), cnt(x+1)
    a, b = min(l, rt), max(l, rt)
    d = alg[(o, a, b)]
    if d == 'S': return [x]
    if l == rt: return [(x-1) % n, (x+1) % n]
    # side showing a: if l==a (and l != rt) then left
    if d == 'A': return [(x-1) % n] if l == a else [(x+1) % n]
    return [(x-1) % n] if l == b else [(x+1) % n]

def succ(alg, n, pos):
    """yields (activated set, new pos). Only robots that change position matter; disabled ones handled separately."""
    k = len(pos)
    opts = [moves(alg, n, pos, r) for r in range(k)]
    enabled = [r for r in range(k) if opts[r] != [pos[r]]]
    out = []
    for m in range(1, len(enabled)+1):
        for S in itertools.combinations(enabled, m):
            for dests in itertools.product(*[opts[r] for r in S]):
                np = list(pos)
                for r, d in zip(S, dests): np[r] = d
                out.append((frozenset(S), tuple(np)))
    return enabled, out

def analyse(alg, n, start):
    # reachable states
    seen = {start}; stack = [start]; G = {}; EN = {}
    while stack:
        s = stack.pop()
        en, out = succ(alg, n, s)
        G[s] = out; EN[s] = en
        for _, t in out:
            if t not in seen: seen.add(t); stack.append(t)
    # for each node x, subgraph avoiding x; find SCC (or single state) that admits a fair cycle
    for x in range(n):
        nodes = [s for s in seen if x not in s]
        ns = set(nodes)
        for comp in sccs(nodes, lambda s: [t for _, t in G[s] if t in ns]):
            cs = set(comp)
            edges = [(s, S, t) for s in comp for S, t in G[s] if t in cs]
            # robots satisfied: activated on an internal edge, or disabled at some state
            ok = set()
            for s, S, t in edges: ok |= S
            for s in comp: ok |= {r for r in range(3) if r not in EN[s]}
            nontrivial = len(comp) > 1 or edges or any(len(EN[s]) < 3 for s in comp)
            # a single state with some disabled robots: the disabled can be activated forever only if all robots fine
            if nontrivial and ok == {0,1,2}:
                # need a cycle: if comp is single state with no internal edges, cycle = activating disabled robots only;
                # that needs all robots disabled there (else the enabled one must move eventually)
                return x, comp
    return None

def sccs(nodes, adj):
    index = {}; low = {}; st = []; on = set(); res = []; c = [0]
    sys.setrecursionlimit(100000)
    def strong(v):
        index[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in adj(v):
            if w not in index: strong(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            res.append(comp)
    for v in nodes:
        if v not in index: strong(v)
    return res

if __name__ == '__main__':
    n = int(sys.argv[1])
    starts = sorted({tuple(sorted(p)) for p in itertools.product(range(n), repeat=3)})
    good = []
    for i, alg in enumerate(ALGOS):
        for st in starts:
            if analyse(alg, n, st) is None:
                good.append((i, st))
    print(n, len(ALGOS), 'surviving (alg,start):', len(good))
    for g in good[:20]: print(g, ALGOS[g[0]])
