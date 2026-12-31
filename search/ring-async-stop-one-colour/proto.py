"""Prototype (timing / sanity only) for proof/ring-async-stop-search-plan.md.

Exact decision, for ONE rule table T (one colour, phi = 1, counts view (l, o, r)) and ONE ring
C_n, of the set of starts from which every fair SSYNC execution (Papers/Ooshita2022Ring.lean,
`Execution`) visits every node and reaches a configuration with no enabled robot.

Configurations are count vectors (one colour: robots on a node are interchangeable; fairness is
handled exactly at the count level by the per-node generalised-Buchi condition, see the plan,
Section 3.3).  A rule table maps each canonical view (min(l,r), o, max(l,r)) to
  'N' (no rule), 'S' (move to the neighbour with fewer robots), 'B' (to the one with more)
for l != r, and to 'N' or 'E' (`<- or ->`, direction chosen by the scheduler per robot) for
l == r.  `stay` rules and asymmetric `either` rules are dropped w.l.o.g. (plan, Section 1, W1/W2).
"""
import itertools, sys, time, random

def views(k):
    out = []
    for o in range(1, k + 1):
        for a in range(0, k - o + 1):
            for b in range(a, k - o - a + 1):
                out.append((a, o, b))
    return out

def table_count(k):
    vs = views(k); sym = sum(1 for v in vs if v[0] == v[2])
    return len(vs), sym, len(vs) - sym, 2 ** sym * 3 ** (len(vs) - sym)

def configs(n, k):
    def rec(i, rem):
        if i == n - 1:
            yield (rem,); return
        for x in range(rem + 1):
            for t in rec(i + 1, rem - x): yield (x,) + t
    return list(rec(0, k))

def node_action(T, c, x, n):
    m = c[x]
    if m == 0: return None
    l, r = c[(x - 1) % n], c[(x + 1) % n]
    v = (min(l, r), m, max(l, r)); a = T.get(v, 'N')
    if a == 'N': return None
    if l == r: return 'E'
    small = (x - 1) % n if l < r else (x + 1) % n
    big = (x + 1) % n if l < r else (x - 1) % n
    return small if a == 'S' else big

def succ(T, c, n, fsync=False):
    """(activated-node bitmask, successor) for every non-null SSYNC step (FSYNC if asked)."""
    en = [(x, node_action(T, c, x, n)) for x in range(n)]
    en = [(x, a) for x, a in en if a is not None]
    opts = []
    for x, a in en:
        m = c[x]; o = []
        js = [m] if fsync else range(m + 1)
        for j in js:
            if a == 'E':
                for left in range(j + 1): o.append((x, j, ((x - 1) % n, left), ((x + 1) % n, j - left)))
            else: o.append((x, j, (a, j), (a, 0)))
        opts.append(o)
    res = []
    for choice in itertools.product(*opts):
        if all(ch[1] == 0 for ch in choice): continue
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

def winning_starts(T, n, k, fsync=False):
    C = configs(n, k)
    E = {}; term = {}; dis = {}
    for c in C:
        E[c], term[c] = succ(T, c, n, fsync)
        dis[c] = [c[x] == 0 or node_action(T, c, x, n) is None for x in range(n)]
    adj = {c: [d for _, d in E[c]] for c in C}
    radj = {c: [] for c in C}
    for c in C:
        for d in adj[c]: radj[d].append(c)
    bad = set()
    # (a) a reachable fair non-terminal SCC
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
        if all(hit): bad |= S
    st = list(bad)
    while st:
        d = st.pop()
        for c in radj[d]:
            if c not in bad: bad.add(c); st.append(c)
    # (b) a terminal configuration reached without ever occupying some node x (closed only
    # inside the configurations that leave x empty: a start that occupies x has visited it)
    for x in range(n):
        st = [c for c in C if term[c] and c[x] == 0]; seen = set(st)
        while st:
            d = st.pop()
            for c in radj[d]:
                if c[x] == 0 and c not in seen: seen.add(c); st.append(c)
        bad |= seen
    return [c for c in C if c not in bad]

WALKER = {(0, 1, 2): 'B', (1, 1, 2): 'B', (0, 2, 1): 'S'}

if __name__ == '__main__':
    for k in range(4, 9):
        print('k=%d views=%d sym=%d asym=%d tables=%.3g' % ((k,) + table_count(k)))
    # sanity: the FSYNC walker (RingStopFourOblivious) wins from [1,1,2,0..] in FSYNC
    for n in range(3, 10):
        s = (1, 1, 2) + (0,) * (n - 3)
        if n == 3: s = (1, 1, 2)
        W = winning_starts(WALKER, n, 4, fsync=True)
        Ws = winning_starts(WALKER, n, 4, fsync=False)
        print('walker n=%d FSYNC start wins: %s  #FSYNC-winning=%d  #SSYNC-winning=%d (covering starts excluded: %d)'
              % (n, s in W, len(W), len(Ws), len([c for c in Ws if min(c) == 0])))
    # timing: random stay-free tables, k = 4, 5
    random.seed(1)
    for k, ns in ((4, (6, 8, 10)), (5, (7, 9))):
        vs = views(k)
        for n in ns:
            t0 = time.time(); R = 5
            for _ in range(R):
                T = {v: random.choice('NE' if v[0] == v[2] else 'NSB') for v in vs}
                winning_starts(T, n, k)
            print('k=%d n=%d configs=%d  %.3f s per (T,n) [python]' % (k, n, len(configs(n, k)), (time.time() - t0) / R))
