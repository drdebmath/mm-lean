"""The same algorithm as algo5.py, written on gap words.  A configuration is a 5-tuple g of
gaps; robot i sits between gap g[i-1] and gap g[i] (gap g[i] follows robot i in direction +).
succ(g) returns the list of words reachable by one move of one enabled robot."""
K = 5
from algo5 import L_MOVER
def view(g, i, d):
    if d == 1: return tuple(g[(i + j) % K] for j in range(K))
    return tuple(g[(i - 1 - j) % K] for j in range(K))
def mv(g, i, d):
    g = list(g)
    if d == 1: g[i % K] -= 1; g[(i - 1) % K] += 1
    else: g[(i - 1) % K] -= 1; g[i % K] += 1
    assert min(g) >= 0
    return tuple(g)
def axis(g):
    for i in range(K):
        if view(g, i, 1) == view(g, i, -1): return i
    return None
def moves(g):
    """list of (robot, direction) enabled."""
    a = axis(g)
    if a is not None:
        if g[a] >= 1: return [(a, 1), (a, -1)]
        if g[(a + 1) % K] >= 1: return [((a + 1) % K, 1), ((a - 1) % K, -1)]
        return [((a + 2) % K, 1), ((a - 2) % K, -1)]
    found = set()
    for i in range(K):
        for d in (1, -1):
            if view(g, i, d)[0] == 1 and view(g, i, -d)[0] == 0:
                Y = (i + d) % K
                T = mv(g, Y, -d)
                if axis(T) == i:
                    found.add(((i - d) % K, -d))
    if found:
        assert len(found) == 1, ("ambiguous", g)
        return list(found)
    M = max(g)
    if g.count(M) == 1:
        m = g.index(M)
        hf = tuple(g[(m + 1 + j) % K] for j in range(4))
        hb = tuple(g[(m - 1 - j) % K] for j in range(4))
        if hf <= hb: d, h, chain = 1, hf, [(m + 1 + j) % K for j in range(5)]
        else: d, h, chain = -1, hb, [(m - j) % K for j in range(5)]
        if h in L_MOVER: return [(chain[L_MOVER[h]], d)]
        if h[::-1] in L_MOVER: return [(chain[::-1][L_MOVER[h[::-1]]], -d)]
        if h == (0, 0, 0, 1): return [(chain[0], -d)]
        if h[0] >= 1: return [(chain[0], d)]
        if h[3] >= 1: return [(chain[4], -d)]
        assert h[1] < h[2]
        return [(chain[3], -d)]
    best = None
    for i in range(K):
        for d in (1, -1):
            if view(g, i, d)[0] == M and view(g, i, -d)[0] >= 1:
                k = view(g, i, d)
                if best is None or k < best[0]: best = (k, i, -d)
    return [(best[1], best[2])]
def canon(g):
    out = []
    for s in range(K):
        r = g[s:] + g[:s]; out.append(r); out.append(tuple(reversed(r)))
    return min(out)
def succ(g): return [mv(g, i, d) for i, d in moves(g)]
def legit(g):
    M = max(g)
    if g.count(M) != 1: return False
    m = g.index(M); hf = tuple(g[(m + 1 + j) % K] for j in range(4))
    return hf in L_MOVER or hf[::-1] in L_MOVER
