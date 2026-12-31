"""Count-level oracle for one-colour, phi = 1, terminating ring exploration (Stage 0/1/4 of
proof/ring-async-stop-search-plan.md).  Generalises proto.py:

* rule kinds per canonical view (min(l,r), o, max(l,r)):
    'N' no rule, 'Y' stay (enabled, does not move), 'E' either (scheduler picks the side,
    per robot), 'S' toward the neighbour with fewer robots, 'B' toward the one with more,
    'X' either on an asymmetric view (kept only to unit-test the reductions W1/W2);
* adversaries: 'ssync' (any non-empty subset of the robots), 'central' (one robot per step),
  'pernode' (at most one robot per node per step), 'fsync' (all enabled robots);
* winning_starts(...) returns the starts from which every fair execution of the adversary class
  visits every node and reaches a configuration with no enabled robot; classify(...) also
  returns, for each start, whether it fails by (a) a reachable fair non-terminal SCC (livelock)
  and/or (b) an early stop (a terminal configuration reached without ever occupying some node).

Fairness is decided at the count level (plan, Section 3.3): an SCC is fair iff, for every node
x, some configuration of the SCC has x empty or the robots on x disabled, or some internal edge
activates x.
"""
import itertools

def views(k):
    out = []
    for o in range(1, k + 1):
        for a in range(0, k - o + 1):
            for b in range(a, k - o - a + 1):
                out.append((a, o, b))
    return out

def configs(n, k):
    def rec(i, rem):
        if i == n - 1:
            yield (rem,); return
        for x in range(rem + 1):
            for t in rec(i + 1, rem - x): yield (x,) + t
    return list(rec(0, k))

def node_rule(T, c, x, n):
    """None (empty or rule N); else ('stay',), ('either',), ('to', y)."""
    m = c[x]
    if m == 0: return None
    l, r = c[(x - 1) % n], c[(x + 1) % n]
    a = T.get((min(l, r), m, max(l, r)), 'N')
    if a == 'N': return None
    if a == 'Y': return ('stay',)
    if a in ('E', 'X'): return ('either',)
    assert l != r
    small = (x - 1) % n if l < r else (x + 1) % n
    big = (x + 1) % n if l < r else (x - 1) % n
    return ('to', small if a == 'S' else big)

def succ(T, c, n, adv='ssync'):
    """(activated-node mask, successor) for every non-null step; and the 'terminal' flag."""
    en = [(x, node_rule(T, c, x, n)) for x in range(n)]
    en = [(x, a) for x, a in en if a is not None]
    opts = []
    for x, a in en:
        m = c[x]
        if adv == 'ssync': js = range(m + 1)
        elif adv == 'fsync': js = [m]
        elif adv == 'pernode': js = [0, 1]
        elif adv == 'central': js = [0, 1]
        else: raise ValueError(adv)
        o = []
        for j in js:
            if a[0] == 'either':
                for left in range(j + 1): o.append((x, j, ((x - 1) % n, left), ((x + 1) % n, j - left)))
            elif a[0] == 'stay':
                o.append((x, j, (x, j), (x, 0)))
            else:
                o.append((x, j, (a[1], j), (a[1], 0)))
        opts.append(o)
    res = []
    for choice in itertools.product(*opts):
        act = sum(1 for ch in choice if ch[1])
        if act == 0: continue
        if adv == 'central' and act != 1: continue
        d = list(c); mask = 0
        for x, j, (y1, j1), (y2, j2) in choice:
            if j: mask |= 1 << x
            d[x] -= j; d[y1] += j1; d[y2] += j2
        res.append((mask, tuple(d)))
    return res, not en

def tarjan(nodes, adj):
    idx = {}; low = {}; on = set(); st = []; out = []; c = 0
    for s in nodes:
        if s in idx: continue
        work = [(s, iter(adj[s]))]; idx[s] = low[s] = c; c += 1; st.append(s); on.add(s)
        while work:
            v, it = work[-1]; adv = False
            for w in it:
                if w not in idx:
                    idx[w] = low[w] = c; c += 1; st.append(w); on.add(w)
                    work.append((w, iter(adj[w]))); adv = True; break
                elif w in on: low[v] = min(low[v], idx[w])
            if adv: continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = st.pop(); on.discard(w); comp.append(w)
                    if w == v: break
                out.append(comp)
    return out

def classify(T, n, k, adv='ssync'):
    """dict start -> (fails_a, fails_b) for every count vector on C_n."""
    C = configs(n, k)
    E = {}; term = {}; dis = {}
    for c in C:
        E[c], term[c] = succ(T, c, n, adv)
        dis[c] = [c[x] == 0 or node_rule(T, c, x, n) is None for x in range(n)]
    adj = {c: [d for _, d in E[c]] for c in C}
    radj = {c: [] for c in C}
    for c in C:
        for d in adj[c]: radj[d].append(c)
    bad_a = set()
    for comp in tarjan(C, adj):
        S = set(comp)
        if len(comp) == 1 and comp[0] not in adj[comp[0]]: continue
        hit = [False] * n
        for c in comp:
            for x in range(n):
                if dis[c][x]: hit[x] = True
            for mask, d in E[c]:
                if d in S:
                    for x in range(n):
                        if mask >> x & 1: hit[x] = True
        if all(hit): bad_a |= S
    st = list(bad_a)
    while st:
        d = st.pop()
        for c in radj[d]:
            if c not in bad_a: bad_a.add(c); st.append(c)
    bad_b = set()
    for x in range(n):
        st = [c for c in C if term[c] and c[x] == 0]; seen = set(st)
        while st:
            d = st.pop()
            for c in radj[d]:
                if c[x] == 0 and c not in seen: seen.add(c); st.append(c)
        bad_b |= seen
    return {c: (c in bad_a, c in bad_b) for c in C}

def winning_starts(T, n, k, adv='ssync'):
    return [c for c, (a, b) in classify(T, n, k, adv).items() if not a and not b]

def all_tables(k):
    vs = views(k)
    doms = ['NE' if v[0] == v[2] else 'NSB' for v in vs]
    for vals in itertools.product(*doms):
        yield dict(zip(vs, vals))
