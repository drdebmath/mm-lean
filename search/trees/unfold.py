"""Computer check of the unfolding lemma (proof/trees-known-n.md, Lemma 3).

Gamma = Z2*Z2*Z2, elements = reduced words over colours {0,1,2} (tuples).
A deep tree T: centre v = identity, every node at distance < H from v has degree 3,
edges between degree-3 nodes carry the same port (= colour) at both ends.
Leaves have the single port 0.

For a random K-state robot R that halts on T (started at a leaf w0), the script
  1. decomposes the run into short trips and long trips,
  2. computes for each long trip the translation G (y_{s+p} = G y_s) and its
     translation length l, and the block isometries gamma_{k+1} = gamma_k G^{D/l},
  3. builds the (infinite) unfolded tree T' implicitly, checks that the plug
     branches are consistent (pairwise disjoint, same centre => same plug),
  4. simulates R on T' and checks that it halts at time
     (halting time in T) + sum_k m_k p_k, in the same state, having visited a
     finite set V' (so on V' plus its neighbours, padded, R halts unexplored),
     and |V'| <= K|T-run| + K^2 D + 1.
"""
import random, sys
from math import gcd

def red(w):
    out = []
    for c in w:
        if out and out[-1] == c:
            out.pop()
        else:
            out.append(c)
    return tuple(out)

def mul(a, b):
    return red(a + b)

def inv(a):
    return tuple(reversed(a))

def power(g, m):
    r = ()
    for _ in range(m):
        r = mul(r, g)
    return r

def cyc_len(g):
    g = list(g)
    while len(g) >= 2 and g[0] == g[-1]:
        g = g[1:-1]
    return len(g)

def lcm_upto(K):
    L = 1
    for i in range(1, K + 1):
        L = L * i // gcd(L, i)
    return L

class DeepTree:
    """Nodes: reduced words z. internal(z) for |z|<H always; for H<=|z|<H+E a
    pseudo-random bit (seeded); |z| = H+E: leaf. z in T iff all proper prefixes
    are internal."""
    def __init__(self, H, E, seed):
        self.H, self.E, self.seed = H, E, seed
    def internal(self, z):
        if len(z) < self.H:
            return True
        if len(z) >= self.H + self.E:
            return False
        return hash((self.seed, z)) % 3 != 0

class Robot:
    def __init__(self, K, rng, phalt=0.15):
        self.K = K
        self.lam = [rng.randrange(3) for _ in range(K)]
        self.delta = {}
        for s in range(K):
            for d in (1, 3):
                for i in range(d):
                    self.delta[(s, i, d)] = rng.randrange(K)
        self.halt = set(s for s in range(1, K) if rng.random() < phalt)
        self.s0 = 0

def step(robot, tree_internal, z, s):
    """One move from node z (state s). tree_internal(z) -> True/False (degree 3/1).
    Returns (z', s', entry_port, degree)."""
    if tree_internal(z):
        c = robot.lam[s] % 3
        z2 = mul(z, (c,))
    else:
        c = z[-1]          # leaf: only edge goes to parent
        z2 = z[:-1]
    if tree_internal(z2):
        port, deg = c, 3
    else:
        port, deg = 0, 1
    return z2, robot.delta[(s, port, deg)], port, deg

def run(robot, tree_internal, w0, cap):
    """Return (trace, halted). trace = list of (z, s) for t = 0..end."""
    z, s = w0, robot.s0
    trace = [(z, s)]
    seen = set()
    for _ in range(cap):
        if s in robot.halt:
            return trace, True
        if (z, s) in seen:
            return trace, False
        seen.add((z, s))
        z, s, _, _ = step(robot, tree_internal, z, s)
        trace.append((z, s))
    return trace, False

def autonomous(robot, sigma):
    """State sequence F^i(sigma) while seeing only degree-3 nodes."""
    seq, pos = [], {}
    s = sigma
    while s not in pos:
        pos[s] = len(seq)
        seq.append(s)
        if s in robot.halt:
            return seq, None, None
        s = robot.delta[(s, robot.lam[s] % 3, 3)]
    t = pos[s]
    return seq, t, len(seq) - t

def analyse(robot, T, w0, D, cap=200000, Dmin=None):
    trace, halted = run(robot, T.internal, w0, cap)
    if not halted:
        return None
    term_times = [i for i, (z, s) in enumerate(trace) if not T.internal(z)]
    longs = []
    for a, b in zip(term_times, term_times[1:]):
        za, zb = trace[a][0], trace[b][0]
        if za[0] != zb[0]:
            longs.append((a, b))
    if D is None:
        Ls = 1
        for (a, b) in longs:
            seq, t, p = autonomous(robot, trace[a + 1][1])
            if t is None:
                return 'skip'   # halting state in the autonomous phase: only possible
                                # when long trips are shorter than K (H < 16K)
            cols = [robot.lam[x] % 3 for x in seq]
            y = trace[a + 1][0]
            for i in range(t):
                y = mul(y, (cols[i],))
            G = mul(mul(y, tuple(cols[t:t + p])), inv(y))
            l = cyc_len(G)
            Ls = Ls * l // gcd(Ls, l)
        D = Ls * (-(-Dmin // Ls))
    # block isometries
    gam = [()]
    js = [w0[0]]
    shifts = 0
    for (a, b) in longs:
        Z0, sigma = trace[a + 1]          # first internal node of the excursion
        seq, t, p = autonomous(robot, sigma)
        assert t is not None, "long trip cannot halt"
        cols = [robot.lam[s] % 3 for s in seq]
        y = Z0
        for i in range(t):
            y = mul(y, (cols[i],))
        w = tuple(cols[t:t + p])
        G = mul(mul(y, w), inv(y))
        l = cyc_len(G)
        assert l >= 1 and mul(G, G) != (), "long trip must be escaping"
        assert D % l == 0
        m = D // l
        shifts += m * p
        gam.append(mul(gam[-1], power(G, m)))
        js.append(trace[b][0][0])
    # consistency of blocks
    blocks = {}
    for g, j in zip(gam, js):
        if g in blocks:
            assert blocks[g] == j, "same centre, different plug"
        blocks[g] = j
    B = list(blocks.items())
    for g1, j1 in B:
        for g2, j2 in B:
            if g1 != g2:
                rel = mul(inv(g1), g2)    # centre 2 in block-1 coordinates
                assert not (len(rel) >= 1 and rel[0] == j1), "centre inside a plug"
    def internal2(z):
        hit = None
        for g, j in B:
            rel = mul(inv(g), z)
            if rel and rel[0] == j:
                assert hit is None
                hit = rel
        if hit is None:
            return True
        return T.internal(hit)
    trace2, halted2 = run(robot, internal2, w0, cap + shifts + 10)
    assert halted2, "robot does not halt in T'"
    assert len(trace2) == len(trace) + shifts, (len(trace2), len(trace), shifts)
    assert trace2[-1][1] == trace[-1][1]
    V = len(set(z for z, s in trace2))
    K = robot.K
    assert V <= K * len(trace) + K * K * D + 1
    return dict(steps=len(trace), longs=len(longs), blocks=len(B), V=V,
                distinct_T=len(set(z for z, s in trace)))

def adaptive_start(robot, H, rng):
    """Choose a leaf w0 of the ball of radius H so that the first excursion
    heads towards the centre (to provoke long trips)."""
    c = rng.randrange(3)
    sigma = robot.delta[(robot.s0, c, 3)]
    seq, t, p = autonomous(robot, sigma)
    if t is None:
        return None
    cols = [robot.lam[s] % 3 for s in seq]
    Z = ()
    i = 0
    while len(Z) < H - 1 and i < 50 * H:
        Z = mul(Z, (cols[i] if i < len(cols) else cols[t + (i - t) % p],))
        i += 1
    if len(Z) != H - 1 or Z[0] == c:
        return None
    u0 = inv(Z)
    w0 = mul(u0, (c,))
    return w0 if len(w0) == H else None

def main(trials=20000, seed=1):
    rng = random.Random(seed)
    stats = dict(ok=0, long1=0, long2=0, long3=0, maxblocks=0)
    for it in range(trials):
        K = rng.randrange(3, 9)
        H = 16 * K if rng.random() < 0.5 else 8 * K + 2
        E = rng.choice([0, 0, 2, 4])
        L = lcm_upto(K)
        D = L * (-(-16 * K // L))     # least multiple of lcm(1..K) that is >= 16K
        robot = Robot(K, rng, phalt=rng.choice([0.05, 0.15, 0.3]))
        T = DeepTree(H, E, rng.random())
        w0 = adaptive_start(robot, H, rng) if E == 0 else None
        if w0 is None:
            # random leaf of the ball (E = 0) or of the deep random tree
            z = ()
            while T.internal(z):
                z = mul(z, (rng.choice([c for c in range(3) if not z or c != z[-1]]),))
            w0 = z
        try:
            r = analyse(robot, T, w0, D)
        except AssertionError as e:
            print("FAIL", it, K, H, E, D, e)
            raise
        if r is None:
            continue
        stats['ok'] += 1
        if r['longs'] >= 1: stats['long1'] += 1
        if r['longs'] >= 2: stats['long2'] += 1
        if r['longs'] >= 3: stats['long3'] += 1
        stats['maxblocks'] = max(stats['maxblocks'], r['blocks'])
    print(stats)

class BasicWalkCounter:
    """Basic walk; counts occurrences of a short random input pattern and halts
    at the c-th occurrence. State = 3*(c_count*(Lp+1) + q) + e."""
    def __init__(self, Lp, c, rng):
        syms = [(0, 1), (0, 3), (1, 3), (2, 3)]
        P = [rng.choice(syms) for _ in range(Lp)]
        def nxt(q, a):
            w = P[:q] + [a]
            for L in range(min(len(w), Lp), -1, -1):
                if w[len(w) - L:] == P[:L]:
                    return L
        Qd = Lp + 1
        Q = Qd * (c + 1)
        self.K = 3 * Q
        self.lam = [(s % 3 + 1) % 3 for s in range(self.K)]
        self.delta = {}
        for s in range(self.K):
            cq = s // 3
            cnt, q = divmod(cq, Qd)
            for d in (1, 3):
                for i in range(d):
                    if cnt == c:
                        n2, q2 = cnt, q
                    else:
                        q2 = nxt(q, (i, d))
                        n2 = cnt
                        if q2 == Lp:
                            n2, q2 = cnt + 1, 0
                    self.delta[(s, i, d)] = 3 * (n2 * Qd + q2) + i
        self.halt = set(s for s in range(self.K) if (s // 3) // Qd == c)
        self.s0 = 0

def main3(trials, seed):
    rng = random.Random(seed)
    stats = dict(ok=0, long1=0, long2=0, long3=0, long5=0, maxlongs=0, maxblocks=0)
    for it in range(trials):
        robot = BasicWalkCounter(rng.randrange(2, 5), rng.randrange(100, 3000), rng)
        H = rng.randrange(8, 12)
        E = rng.choice([1, 2, 3])
        T = DeepTree(H, E, rng.random())
        z = ()
        while T.internal(z):
            z = mul(z, (rng.choice([c for c in range(3) if not z or c != z[-1]]),))
        try:
            r = analyse(robot, T, z, None, cap=2000000, Dmin=48)
        except AssertionError as e:
            print("FAIL", it, H, E, e)
            raise
        if r is None:
            continue
        if r == 'skip':
            stats['skip'] = stats.get('skip', 0) + 1
            continue
        stats['ok'] += 1
        for k in (1, 2, 3, 5):
            if r['longs'] >= k: stats['long%d' % k] += 1
        stats['maxlongs'] = max(stats['maxlongs'], r['longs'])
        stats['maxblocks'] = max(stats['maxblocks'], r['blocks'])
    print(stats)

class BasicWalkDetector:
    """Basic walk (leave by entry port + 1) with a random Q-state detector of the
    input sequence; halts when the detector enters its accepting state.
    State = (entry port e, detector state q) encoded as 3*q + e; K = 3Q."""
    def __init__(self, Q, rng, pattern=False):
        self.K = 3 * Q
        if pattern:   # KMP automaton of a random input word of length Q-1
            syms = [(0, 1), (0, 3), (1, 3), (2, 3)]
            P = [rng.choice(syms) for _ in range(Q - 1)]
            def nxt(q, a):
                w = P[:q] + [a]
                for L in range(min(len(w), Q - 1), -1, -1):
                    if w[len(w) - L:] == P[:L]:
                        return L
            dq = {(q, i, d): (nxt(q, (i, d)) if q < Q - 1 else q)
                  for q in range(Q) for d in (1, 3) for i in range(d)}
        else:
            dq = {(q, i, d): rng.randrange(Q) for q in range(Q) for d in (1, 3) for i in range(d)}
        acc = Q - 1
        self.lam = [(s % 3 + 1) % 3 for s in range(self.K)]
        self.delta = {}
        for s in range(self.K):
            q = s // 3
            for d in (1, 3):
                for i in range(d):
                    self.delta[(s, i, d)] = 3 * dq[(q, i, d)] + i
        self.halt = set(s for s in range(self.K) if s // 3 == acc)
        self.s0 = 0

def main2(trials, seed):
    rng = random.Random(seed)
    stats = dict(ok=0, long1=0, long2=0, long3=0, long5=0, maxlongs=0, maxblocks=0)
    for it in range(trials):
        Q = rng.randrange(3, 8)
        robot = BasicWalkDetector(Q, rng, pattern=True)
        H = rng.randrange(4, 9)
        E = rng.choice([1, 2, 3, 4])
        T = DeepTree(H, E, rng.random())
        z = ()
        while T.internal(z):
            z = mul(z, (rng.choice([c for c in range(3) if not z or c != z[-1]]),))
        try:
            r = analyse(robot, T, z, None, cap=400000, Dmin=16 * robot.K)
        except AssertionError as e:
            print("FAIL", it, Q, H, E, e)
            raise
        if r is None:
            continue
        if r == 'skip':
            stats['skip'] = stats.get('skip', 0) + 1
            continue
        stats['ok'] += 1
        for k in (1, 2, 3, 5):
            if r['longs'] >= k: stats['long%d' % k] += 1
        stats['maxlongs'] = max(stats['maxlongs'], r['longs'])
        stats['maxblocks'] = max(stats['maxblocks'], r['blocks'])
    print(stats)

if __name__ == '__main__' and len(sys.argv) > 3 and sys.argv[3] == 'counter':
    main3(int(sys.argv[1]), int(sys.argv[2]))
elif __name__ == '__main__' and len(sys.argv) > 3 and sys.argv[3] == 'basic':
    main2(int(sys.argv[1]), int(sys.argv[2]))
elif __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20000,
         int(sys.argv[2]) if len(sys.argv) > 2 else 1)
