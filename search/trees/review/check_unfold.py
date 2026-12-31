"""Independent referee check of Lemma 3 (unfolding) of proof/trees-known-n.md.

Differences from the author's search/trees/unfold.py:
  * trees may contain degree-2 terminals (as produced by Lemma 0);
  * K_eff := max over all excursions of the run of (t+p) (or index of the first final
    state + 1); all geometric margins of Sections 4.2-4.3 only use this quantity, so an
    instance is "in hypothesis" iff H >= 16*K_eff and D is a multiple of lcm(1..K_eff)
    with D >= 16*K_eff.  This lets us use "modal" robots with many states (hence many
    long trips) but short autonomous cycles;
  * invariants (C1)-(C3), (I1)-(I3) and the distance claims are checked numerically;
  * the final tree T'' (visited set of T' plus neighbours) is built EXPLICITLY as a
    finite port-labelled graph, validated (tree, max degree 3, ports a bijection) and the
    robot is re-simulated on it with a plain simulator that knows nothing about Gamma.
"""
import random, sys
from math import gcd

def red(w):
    out = []
    for c in w:
        if out and out[-1] == c: out.pop()
        else: out.append(c)
    return tuple(out)
def mul(a, b):
    # fast reduction of a*b where a, b reduced
    i = 0
    n = min(len(a), len(b))
    while i < n and a[len(a)-1-i] == b[i]: i += 1
    return a[:len(a)-i] + b[i:]
def inv(a): return tuple(reversed(a))
def power(g, m):
    r = ()
    for _ in range(m): r = mul(r, g)
    return r
def dist(a, b): return len(mul(inv(a), b))
def cyc_len(g):
    g = list(g)
    while len(g) >= 2 and g[0] == g[-1]: g = g[1:-1]
    return len(g)
def lcm_upto(K):
    L = 1
    for i in range(1, K+1): L = L*i//gcd(L, i)
    return L

class Tree:
    """Implicit deep coloured tree, centre = identity. |z|<H: internal.
    H<=|z|<H+E: internal / degree-2 terminal / leaf by hash. Child of a degree-2
    terminal is a leaf (Lemma 0 style)."""
    def __init__(s, H, E, seed, p2=0.15, pleaf=0.25):
        s.H, s.E, s.seed, s.p2, s.pleaf = H, E, seed, p2, pleaf
        s.cache = {}
    def kind(s, z):  # assumes z in T
        if len(z) < s.H: return 3
        r = s.cache.get(z)
        if r is not None: return r
        r = s._kind0(z)
        s.cache[z] = r
        return r
    def _kind0(s, z):
        if len(z) < s.H: return 3
        if len(z) >= s.H + 1 and s._kind0(z[:-1]) == 2: return 1
        if len(z) >= s.H + s.E: return 1
        x = random.Random(hash((s.seed, z))).random()
        if x < s.pleaf: return 1
        if x < s.pleaf + s.p2: return 2
        return 3
    def h(s, z): return hash((s.seed, z, 'h')) & 1          # parent port of a deg-2 node
    def child2(s, z): return min(c for c in range(3) if c != z[-1])
    def deg(s, z): return s.kind(z)
    def nbr(s, z, p):
        k = s.kind(z)
        if k == 3:
            z2 = mul(z, (p,))
        elif k == 1:
            z2 = z[:-1]
        else:
            z2 = z[:-1] if p == s.h(z) else z + (s.child2(z),)
        return z2, s.port_at(z2, z)
    def port_at(s, y, x):  # port at y of edge {y,x}
        k = s.kind(y)
        if k == 3: return mul(inv(y), x)[0]
        if k == 1: return 0
        return s.h(y) if len(x) < len(y) else 1 - s.h(y)

class Robot:
    def __init__(s, K, lam, delta, final, s0=0):
        s.K, s.lam, s.delta, s.final, s.s0 = K, lam, delta, final, s0
def random_robot(K, rng, phalt):
    lam = [rng.randrange(3) for _ in range(K)]
    delta = {(q, i, d): rng.randrange(K) for q in range(K) for d in (1, 2, 3) for i in range(d)}
    final = set(q for q in range(1, K) if rng.random() < phalt)
    return Robot(K, lam, delta, final)
def modal_robot(M, rng, phalt):
    """M modes, each an autonomous cycle of length 1..3; mode switches only on inputs
    that cannot occur in an autonomous internal walk."""
    states = []
    for m in range(M):
        L = rng.choice([1, 2, 2, 3, 3])
        cols = [rng.randrange(3)]
        while len(cols) < L:
            cols.append(rng.choice([c for c in range(3) if c != cols[-1]]))
        base = len(states)
        for i in range(L): states.append((base, L, cols[i]))
    K = len(states) + 1
    FIN = K - 1
    lam = [st[2] for st in states] + [0]
    delta = {}
    for q in range(K):
        for d in (1, 2, 3):
            for i in range(d):
                if q == FIN: delta[(q, i, d)] = FIN; continue
                base, L, c = states[q]
                if d == 3 and i == c:
                    delta[(q, i, d)] = base + (q - base + 1) % L
                else:
                    delta[(q, i, d)] = FIN if rng.random() < phalt else rng.randrange(K-1)
    return Robot(K, lam, delta, {FIN})

def simulate(R, deg, nbr, start, cap):
    z, s = start, R.s0
    trace = [(z, s)]
    seen = set()
    while len(trace) <= cap:
        if s in R.final: return trace, True
        if (z, s) in seen: return trace, False
        seen.add((z, s))
        d = deg(z)
        z, port = nbr(z, R.lam[s] % d)
        s = R.delta[(s, port, deg(z))]
        trace.append((z, s))
    return trace, False

def autonomous(R, sigma):
    seq, pos, s = [], {}, sigma
    while s not in pos:
        pos[s] = len(seq); seq.append(s)
        if s in R.final: return seq, None, None, len(seq)
        s = R.delta[(s, R.lam[s] % 3, 3)]
    t = pos[s]
    return seq, t, len(seq)-t, len(seq)

def walk_word(R, seq, t, p, n):
    cols = []
    for i in range(n):
        st = seq[i] if i < len(seq) else seq[t + (i - t) % p]
        cols.append(R.lam[st] % 3)
    return cols

class Fail(Exception): pass
def check(cond, msg):
    if not cond: raise Fail(msg)

def analyse(R, T, w0, cap=200000, Dmin=None):
    trace, halted = simulate(R, T.deg, T.nbr, w0, cap)
    if not halted: return None
    H = T.H
    terms = [i for i, (z, s) in enumerate(trace) if T.deg(z) != 3]
    check(terms[0] == 0, "start is a terminal")
    # excursions; K_eff
    Keff = 1
    exc = []
    for a, b in zip(terms, terms[1:] + [None]):
        if b is not None and b == a + 1: continue
        if a + 1 >= len(trace): continue
        seq, t, p, ln = autonomous(R, trace[a+1][1])
        Keff = max(Keff, ln)
        exc.append((a, b, seq, t, p))
    longs = [(a, b) for a, b in zip(terms, terms[1:]) if trace[a][0][0] != trace[b][0][0]]
    inhyp = H >= 16 * Keff
    K = Keff
    # (C1)
    vstates = [s for z, s in trace if z == ()]
    check(len(vstates) == len(set(vstates)), "v visited twice in same state")
    check(len(longs) <= len(set(vstates)), "C1")
    data = []
    for (a, b) in longs:
        seq, t, p, ln = autonomous(R, trace[a+1][1])
        check(t is not None, "long trip of type H")
        Z0 = trace[a+1][0]
        cols = walk_word(R, seq, t, p, t + p)
        Zt = Z0
        for c in cols[:t]: Zt = mul(Zt, (c,))
        G = mul(mul(Zt, tuple(cols[t:t+p])), inv(Zt))
        check(mul(G, G) != (), "long trip bounded (G^2=1)")
        l = cyc_len(G)
        check(2 <= l <= p, "translation length")
        tau = b - (a + 1)
        data.append(dict(a=a, b=b, seq=seq, t=t, p=p, G=G, l=l, tau=tau, Z0=Z0,
                         j=trace[a][0][0], j2=trace[b][0][0]))
        if inhyp:
            # axis through v: d(v, Gv) == l
            check(len(G) == l, "C2: axis does not pass through v")
            # orientation: first letter of G (direction of translation from v) is j2, last is j
            check(G[0] == trace[b][0][0] and G[-1] == trace[a][0][0], "C2 orientation")
    # (C3) numerically, in hypothesis
    if inhyp:
        bounds = [0] + [b for a, b in longs]
        ends = [a for a, b in longs] + [len(trace)-1]
        for k, (st, en) in enumerate(zip(bounds, ends)):
            jk = trace[st][0][0]
            for i in range(st, en+1):
                z = trace[i][0]
                check(len(z) <= 8*K or (len(z) > 0 and z[0] == jk), "C3 violated")
    if Dmin is None:
        L = lcm_upto(K)
        D = L * (-(-16*K // L))
    else:   # out-of-hypothesis stress mode: D = multiple of the observed l's
        L = 1
        for d in data: L = L*d['l']//gcd(L, d['l'])
        D = L * (-(-Dmin // L))
    for d in data: check(D % d['l'] == 0, "l does not divide D")
    # blocks
    gam, js = [()], [trace[0][0][0]]
    shift = 0
    for d in data:
        m = D // d['l']; shift += m * d['p']
        gam.append(mul(gam[-1], power(d['G'], m)))
        js.append(d['j2'])
    blocks = {}
    for g, j in zip(gam, js):
        if g in blocks: check(blocks[g] == j, "same centre, different plug")
        blocks[g] = j
    B = list(blocks.items())
    for g1, j1 in B:
        for g2, j2 in B:
            if g1 != g2:
                rel = mul(inv(g1), g2)
                check(not (rel and rel[0] == j1), "centre inside plug branch")
    # corridors
    cors = [(gam[k], gam[k+1]) for k in range(len(data))]
    fresh = 0
    if inhyp:
        cents = list(blocks.keys())
        for i in range(len(cents)):
            for j in range(i+1, len(cents)):
                check(dist(cents[i], cents[j]) >= D - 4*K, "I1")
        for (x, y) in cors:
            dxy = dist(x, y)
            check(dxy == D, "corridor length")
            for c in cents:
                if c != x and c != y:
                    dd = (dist(c, x) + dist(c, y) - dxy) // 2
                    check(dd >= D - 6*K, "I2")
            # corridor nodes vs plug branches
            path = mul(inv(x), y)
            z = x
            for c in path:
                z = mul(z, (c,))
                for g, j in B:
                    rel = mul(inv(g), z)
                    check(not (rel and rel[0] == j), "I3: corridor meets plug branch")
    seen_c = {()}
    for k in range(1, len(gam)):
        if gam[k] not in seen_c: fresh += 1; seen_c.add(gam[k])
    # T'
    memo = {}
    def where(z):
        r = memo.get(z)
        if r is not None: return r
        hit = None
        for g, j in B:
            rel = mul(inv(g), z)
            if rel and rel[0] == j:
                check(hit is None, "plug branches overlap")
                hit = rel
        memo[z] = hit if hit is not None else False
        return memo[z]
    def deg2(z):
        r = where(z)
        return 3 if r is False else T.deg(r)
    def nbr2(z, p):
        r = where(z)
        if r is False:
            z2 = mul(z, (p,))
        else:
            g = mul(z, inv(r))
            r2, _ = T.nbr(r, p)
            z2 = mul(g, r2)
        r2 = where(z2)
        if r2 is False: return z2, mul(inv(z2), z)[0]
        g2 = mul(z2, inv(r2))
        return z2, T.port_at(r2, mul(inv(g2), z))
    trace2, halted2 = simulate(R, deg2, nbr2, w0, len(trace) + shift + 10)
    check(halted2, "robot does not halt in T'")
    check(len(trace2) == len(trace) + shift, "halting time")
    check(trace2[-1][1] == trace[-1][1], "final state")
    V = set(z for z, s in trace2)
    check(len(V) <= len(trace) + shift, "visited count")
    if inhyp:
        check(shift <= len(data) * D * K // 2, "sum m p bound")
    # explicit T''
    ids = {}
    def nid(z):
        if z not in ids: ids[z] = len(ids)
        return ids[z]
    adj = {}
    back = {}
    for z in V:
        d = deg2(z)
        x = nid(z)
        adj[x] = [None]*d
        for p in range(d):
            z2, q = nbr2(z, p)
            adj[x][p] = (nid(z2), q)
            if z2 not in V: back.setdefault(z2, []).append((x, p))
    for z, nb in back.items():
        x = ids[z]
        check(len(nb) == 1, "boundary node with != 1 visited neighbour")
        adj[x] = [nb[0]]
        y, p = nb[0]
        adj[y][p] = (x, 0)
    n2 = len(adj)
    # validate
    edges = set()
    for x, lst in adj.items():
        check(len(lst) <= 3, "degree > 3")
        for p, (y, q) in enumerate(lst):
            check(adj[y][q] == (x, p), "port inconsistency")
            edges.add((min(x, y), max(x, y)))
    check(len(edges) == n2 - 1, "not a tree (edge count)")
    comp, stack = {0}, [0]
    while stack:
        x = stack.pop()
        for y, q in adj[x]:
            if y not in comp: comp.add(y); stack.append(y)
    check(len(comp) == n2, "not connected")
    deg3 = lambda x: len(adj[x])
    nbr3 = lambda x, p: adj[x][p]
    trace3, halted3 = simulate(R, deg3, nbr3, ids[w0], len(trace2) + 5)
    check(halted3, "no halt on T''")
    vis3 = set(x for x, s in trace3)
    check(len(vis3) < n2, "T'' fully explored")
    return dict(inhyp=inhyp, Keff=K, longs=len(longs), blocks=len(B), fresh=fresh, n2=n2,
                steps=len(trace), D=D)

def adaptive_start(R, H, rng):
    c = rng.randrange(3)
    seq, t, p, ln = autonomous(R, R.delta[(R.s0, c, 3)])
    if t is None: return None
    cols = walk_word(R, seq, t, p, 60*H)
    Z = ()
    for x in cols:
        Z = mul(Z, (x,))
        if len(Z) == H - 1: break
    if len(Z) != H - 1 or Z[0] == c: return None
    w0 = mul(inv(Z), (c,))
    return w0 if len(w0) == H else None

def random_leaf(T, rng):
    z = ()
    while T.deg(z) != 1:
        if T.deg(z) == 2: z = z + (T.child2(z),)
        else: z = mul(z, (rng.choice([c for c in range(3) if not z or c != z[-1]]),))
    return z

def main(trials, seed, kind):
    rng = random.Random(seed)
    st = dict(halted=0, inhyp=0, inhyp_long1=0, inhyp_long2=0, inhyp_long3=0,
              inhyp_fresh2=0, maxlongs_inhyp=0, maxfresh_inhyp=0, out=0, out_fail={})
    for it in range(trials):
        Dmin = None
        if kind == 'counter':
            sys.path.insert(0, 'search/trees')
            from unfold import BasicWalkCounter
            import random as _r
            R0 = BasicWalkCounter(rng.randrange(2, 5), rng.randrange(100, 3000), rng)
            delta = dict(R0.delta)
            for q in range(R0.K):            # degree-2 inputs: behave like the basic walk
                for i in range(2): delta[(q, i, 2)] = R0.delta[(q, 0, 3)] if False else 3*((q//3)) + i
            R = Robot(R0.K, R0.lam, delta, R0.halt, 0)
            H = rng.randrange(8, 12); Dmin = 48
        elif kind == 'random':
            K = rng.randrange(3, 7)
            R = random_robot(K, rng, rng.choice([0.05, 0.15, 0.3]))
            H = 16 * K if rng.random() < 0.7 else rng.randrange(6, 16*K)
        else:
            R = modal_robot(rng.randrange(2, 12), rng, rng.choice([0.02, 0.05, 0.1]))
            H = rng.choice([48, 48, 48, 32, 20])
        E = rng.choice([0, 0, 2, 4, 6]) if kind != 'counter' else rng.choice([1, 2, 3])
        T = Tree(H, E, rng.random())
        w0 = adaptive_start(R, H, rng) if (E == 0 or rng.random() < 0.5) else None
        if w0 is None or not (len(w0) == H and T.deg(w0) == 1):
            w0 = random_leaf(T, rng)
        try:
            r = analyse(R, T, w0, cap=2000000 if Dmin else 200000, Dmin=Dmin)
        except Fail as e:
            # recompute whether in hypothesis to classify
            msg = str(e)
            st['out_fail'][msg] = st['out_fail'].get(msg, 0) + 1
            if msg not in ("long trip of type H",):
                # a failure inside the hypothesis would be a counterexample: report it
                st.setdefault('fail_examples', []).append((it, msg, H, E))
            continue
        if r is None: continue
        st['halted'] += 1
        st['maxfresh_any'] = max(st.get('maxfresh_any', 0), r['fresh'])
        st['maxlongs_any'] = max(st.get('maxlongs_any', 0), r['longs'])
        if r['inhyp']:
            st['inhyp'] += 1
            for k in (1, 2, 3):
                if r['longs'] >= k: st['inhyp_long%d' % k] += 1
            if r['fresh'] >= 2: st['inhyp_fresh2'] += 1
            st['maxlongs_inhyp'] = max(st['maxlongs_inhyp'], r['longs'])
            st['maxfresh_inhyp'] = max(st['maxfresh_inhyp'], r['fresh'])
        else:
            st['out'] += 1
    print(kind, st)

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else 'random')
