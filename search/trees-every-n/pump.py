"""Check of the Corridor Pumping Lemma (proof/trees-known-n-every-n-closure.md, Lemma P).

Model: Moore robot, K states, lam(q) -> exit port lam(q) mod d (port 0 at the start node),
delta[(q, entry port, degree)] -> new state, final states absorbing (the robot stops on entering).

Part A (excursion function, exhaustive for K <= 2, random for K = 3..7):
  corridor v_1..v_L hung below a node l (port 0 at v_i points to l, port 1 to the tip).
  Out_L(q0) = outcome of the robot that has just arrived at v_1 in state q0:
     ('exit', q) : leaves v_1 towards l in state q,
     ('halt', side, dist): halts at distance dist from l (side 0) or from the tip (side 1),
     ('loop',)   : runs forever inside the corridor.
  Claim: L, L' >= K+2 and L = L' mod lcm(1..K)  =>  Out_L = Out_L'.
Part B (end to end): random core tree C (max degree 3, random ports), path of length L at a
  node of C of degree <= 2; plain simulator; halting status and the visited part of C agree for
  L = L' mod lcm(1..K), L, L' >= K+2.
"""
import itertools, random, sys
from math import gcd

def lcm_upto(K):
    r = 1
    for i in range(1, K + 1): r = r * i // gcd(r, i)
    return r

def corridor_outcome(K, lam, d02, d12, d01, final, q0, L):
    # robot at v_1 (position 1) in state q0 (already processed). Corridor positions 1..L.
    if q0 in final: return ('halt', 0, 1)
    pos, q = 1, q0
    tip = False          # has the robot reached the tip yet?
    seen = set()
    while True:
        if (pos, q) in seen: return ('loop',)
        seen.add((pos, q))
        if pos == L:            # tip, degree 1: leaves by port 0 towards v_{L-1}
            tip = True
            if L == 1: return ('exit', q)
            pos, q = L - 1, d12[q]
        elif lam[q] % 2 == 0:   # port 0: towards l
            if pos == 1: return ('exit', q)
            pos, q = pos - 1, d12[q]
        else:
            pos += 1
            q = d01[q] if pos == L else d02[q]
        if q in final:
            # a halt is recorded relative to l before the first tip visit, relative to the tip after
            # (it happens within K-1 steps of that end, Lemma P); position == L counts as 'at the tip'
            if pos == L: tip = True
            return ('halt', 1, L - pos) if tip else ('halt', 0, pos)

def check_robot(K, lam, d02, d12, d01, final, Lam, extra):
    lo = K + 2
    Ls = range(lo, lo + extra * Lam)
    bad = 0
    for q0 in range(K):
        ref = {}
        for L in Ls:
            o = corridor_outcome(K, lam, d02, d12, d01, final, q0, L)
            r = L % Lam
            if r in ref and ref[r] != o: bad += 1
            ref.setdefault(r, o)
    return bad

def partA():
    total = bad = 0
    # exhaustive K = 1, 2 (only parities of lam matter in the corridor)
    for K in (1, 2):
        Lam = lcm_upto(K)
        for lam in itertools.product(range(2), repeat=K):
            for d02 in itertools.product(range(K), repeat=K):
                for d12 in itertools.product(range(K), repeat=K):
                    for d01 in itertools.product(range(K), repeat=K):
                        for fm in range(2 ** K):
                            final = {q for q in range(K) if fm >> q & 1}
                            total += 1
                            bad += check_robot(K, lam, d02, d12, d01, final, Lam, 4)
    print('A exhaustive K<=2: robots', total, 'violations', bad)
    rng = random.Random(1)
    for K in range(3, 8):
        Lam = lcm_upto(K); b = 0; N = 2000 if K <= 5 else 600
        for _ in range(N):
            lam = [rng.randrange(2) for _ in range(K)]
            d02 = [rng.randrange(K) for _ in range(K)]
            d12 = [rng.randrange(K) for _ in range(K)]
            d01 = [rng.randrange(K) for _ in range(K)]
            final = {q for q in range(K) if rng.random() < 0.1}
            b += check_robot(K, lam, d02, d12, d01, final, Lam, 3 if Lam < 100 else 2)
        print('A random K=%d: robots %d violations %d' % (K, N, b))

def threshold_probe():
    """How small can the threshold be? Report the largest L0 at which periodicity fails
    (i.e. some L0 with Out_L0 != Out_{L0 + Lam}) over exhaustive K<=2 and random K=3,4."""
    rng = random.Random(2)
    for K in (1, 2, 3, 4):
        Lam = lcm_upto(K); worst = -1
        robots = []
        if K <= 2:
            for lam in itertools.product(range(2), repeat=K):
                for d02 in itertools.product(range(K), repeat=K):
                    for d12 in itertools.product(range(K), repeat=K):
                        for d01 in itertools.product(range(K), repeat=K):
                            for fm in range(2 ** K):
                                robots.append((lam, d02, d12, d01, {q for q in range(K) if fm >> q & 1}))
        else:
            for _ in range(5000):
                robots.append(([rng.randrange(2) for _ in range(K)], [rng.randrange(K) for _ in range(K)],
                               [rng.randrange(K) for _ in range(K)], [rng.randrange(K) for _ in range(K)],
                               {q for q in range(K) if rng.random() < 0.1}))
        for (lam, d02, d12, d01, final) in robots:
            for q0 in range(K):
                for L in range(1, K + 3):
                    a = corridor_outcome(K, lam, d02, d12, d01, final, q0, L)
                    for j in range(1, 4):
                        if corridor_outcome(K, lam, d02, d12, d01, final, q0, L + j * Lam) != a:
                            worst = max(worst, L); break
        print('threshold probe K=%d: largest L with Out_L != Out_{L+j*Lam}: %d (claim: < K+2 = %d)'
              % (K, worst, K + 2))

# ---------- Part B: end to end on core + path ----------
def random_core(rng, m):
    # random tree on m nodes, max degree 3, random port numbering
    adj = [[] for _ in range(m)]
    for v in range(1, m):
        while True:
            u = rng.randrange(v)
            if len(adj[u]) < 3: break
        adj[u].append(v); adj[v].append(u)
    return adj

def build(core, att, L, rng_ports):
    m = len(core)
    nb = [list(x) for x in core]
    if L > 0:
        nb[att].append(m)
        for i in range(L):
            v = m + i
            nb.append([att if i == 0 else v - 1] + ([v + 1] if i + 1 < L else []))
    # ports: core nodes use a fixed permutation from rng_ports (independent of L); path nodes:
    # port 0 towards the core, port 1 towards the tip.
    ports = []
    for v in range(len(nb)):
        if v < m:
            perm = rng_ports[v][:len(nb[v])] if len(nb[v]) == len(rng_ports[v]) else None
            ports.append(nb[v] if perm is None else [nb[v][i] for i in perm])
        else:
            ports.append(nb[v])
    return ports

def run(ports, lam, delta, final, start, cap=10 ** 6):
    v, s, first = start, 0, True
    seen_core = set(); m_seen = set()
    vis = {v}
    states_seen = set()
    for _ in range(cap):
        if s in final: return True, vis
        if (v, s) in states_seen: return False, vis
        states_seen.add((v, s))
        d = len(ports[v])
        p = 0 if first else lam[s] % d
        first = False
        w = ports[v][p]
        q = ports[w].index(v)
        s = delta[(s, q, len(ports[w]))]
        v = w; vis.add(v)
    raise RuntimeError('cap')

def partB(trials=1500):
    rng = random.Random(3)
    bad = cnt = halts = 0
    for _ in range(trials):
        K = rng.randrange(2, 7); Lam = lcm_upto(K)
        m = rng.randrange(3, 12)
        core = random_core(rng, m)
        cands = [v for v in range(m) if len(core[v]) <= 2]
        att = rng.choice(cands)
        # fixed port permutations per core node, for its final degree
        rp = []
        for v in range(m):
            d = len(core[v]) + (1 if v == att else 0)
            perm = list(range(d)); rng.shuffle(perm); rp.append(perm)
        lam = [rng.randrange(6) for _ in range(K)]
        delta = {(q, i, d): rng.randrange(K) for q in range(K) for d in (1, 2, 3) for i in range(d)}
        final = {q for q in range(1, K) if rng.random() < 0.25}
        start = rng.randrange(m)
        L0 = K + 2 + rng.randrange(Lam)
        ref = None
        for j in range(3):
            L = L0 + j * Lam
            ports = build(core, att, L, rp)
            h, vis = run(ports, lam, delta, final, start)
            key = (h, frozenset(x for x in vis if x < m))
            if ref is None: ref = key
            elif key != ref: bad += 1
            cnt += 1
        halts += ref[0]
    print('B end-to-end: instances', trials, 'runs', cnt, 'halting instances', halts, 'violations', bad)

if __name__ == '__main__':
    import sys
    if 'B' in sys.argv: partB()
    else: partA(); threshold_probe()
