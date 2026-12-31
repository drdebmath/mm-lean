"""Node-level implementation of the whole algorithm for K robots (K odd), written from the
specification in proof/ring-exclusive-multiple-10.md, independently of the gap-word code.
A configuration is a dict node -> multiplicity on the ring Z_n.  decide(conf, n, v) returns
the set of directions (+1/-1) in which the robot(s) on node v may move (empty = stay)."""
K = 7
OVERRIDES = {}   # canonical gap word -> function, small rings only (see report §4.3)

def occupied(conf): return sorted(v for v, c in conf.items() if c > 0)

def oriented_view(nodes, n, v, d):
    """gaps met when walking from robot on v in direction d, one per following robot."""
    out, cur, gap = [], v, 0
    for _ in range(n):
        cur = (cur + d) % n
        if cur in nodes: out.append(gap); gap = 0
        else: gap += 1
        if len(out) == len(nodes): break
    return tuple(out)

def phase_A(nodes, n, v):
    views = {(u, d): oriented_view(nodes, n, u, d) for u in nodes for d in (1, -1)}
    # a reading starting at a gap G in direction d is the view, in direction d, of the robot
    # whose d-side gap is G, rotated so that it starts with G: that is exactly views[(u, d)].
    lam = max(views.values())
    sym = [u for u in nodes if views[(u, 1)] == views[(u, -1)]]
    if not sym:
        (u, d), = [k for k, w in views.items() if w == lam]
        i = next(j for j in range(1, K) if lam[j] >= 1)
        # c_0 is the robot after gap lam[0] starting from u; c_{i-1} is i-1 robots further
        cur, seen = u, 0
        while True:
            cur = (cur + d) % n
            if cur in nodes:
                if seen == i - 1: break
                seen += 1
        return {d} if cur == v else set()
    x = sym[0]
    if (x + 1) % n not in nodes:          # free neighbours (both, by symmetry)
        return {1, -1} if v == x else set()
    # X blocked: ends of X's block move outward
    r = x
    while (r + 1) % n in nodes: r = (r + 1) % n
    l = x
    while (l - 1) % n in nodes: l = (l - 1) % n
    if v == r: return {1}
    if v == l: return {-1}
    return set()

def decide(conf, n, v):
    nodes = occupied(conf)
    towers = [u for u in nodes if conf[u] > 1]
    m = (K - 1) // 2
    if not towers:
        # block?
        for s in nodes:
            if all((s + j) % n in conf and conf[(s + j) % n] for j in range(K)):
                return {1, -1} if v == (s + m) % n else set()     # phase B
        from gapkey import key
        kk = key(nodes, n)
        if kk in OVERRIDES: return OVERRIDES[kk](nodes, n, v)
        return phase_A(nodes, n, v)
    if len(towers) != 1: return set()
    t = towers[0]
    for d in (1, -1):
        occ = lambda j: conf.get((t + d * j) % n, 0) > 0
        # orientation (referee's fix F1): t-1 empty and t-2..t-(m+1) occupied by singles,
        # with exactly one robot outside the fixed group (works for m = 2, i.e. K = 5, too)
        single = lambda j: conf.get((t + d * j) % n, 0) == 1
        if not occ(-1) and all(single(-j) for j in range(2, m + 2)) \
           and all(single(j) for j in range(1, m - 1)):
            # fixed group: t-(m+1)..t-2 singles, t-1 empty, tower t, t+1..t+m-2 singles
            group = {(t + d * j) % n for j in list(range(-(m + 1), -1)) + list(range(0, m - 1))}
            rest = [u for u in nodes if u not in group]
            if len(rest) != 1: continue
            w = rest[0]
            j = ((w - t) * d) % n
            if m - 1 <= j <= n - (m + 3) and v == w: return {d}
            return set()
    return set()
