"""Independent re-implementation of Crawl-5 from the text of proof/ring-exclusive-multiple-3.md
(Section 4.2), written by the referee without reading algo5.py / word5.*.

prescribed(pos, n) -> dict: node u (robot) -> set of target nodes.  Raises Flag on anomalies.
"""
LSHAPES = {(0,0,0,2): 3, (0,0,1,1): 4, (0,0,1,2): 2, (0,1,0,2): 1, (1,0,0,2): 0}

class Flag(Exception):
    pass

def gaps(pos, n):
    p = sorted(pos)
    return p, [(p[(i+1) % 5] - p[i] - 1) % n for i in range(5)]

def view(g, i, d):
    """gaps read from robot i in direction d (+1 = increasing index)."""
    if d == 1:
        return tuple(g[(i+j) % 5] for j in range(5))
    return tuple(g[(i-1-j) % 5] for j in range(5))

def classify(pos, n):
    """returns (rule_name, {node: set(targets)})"""
    p, g = gaps(pos, n)
    step = lambda u, d, k=1: (u + d*k) % n
    # symmetric?
    axis = [i for i in range(5) if view(g, i, 1) == view(g, i, -1)]
    if axis:
        if len(axis) > 1:
            raise Flag("several axis robots (constant word)")
        i = axis[0]; X = p[i]
        a = view(g, i, 1)
        pp, q = a[0], a[1]
        if pp >= 1:
            return "R1sym", {X: {step(X, 1), step(X, -1)}}
        if q >= 1:
            return "T", {step(X, 1): {step(X, 2)}, step(X, -1): {step(X, -2)}}
        return "Tblock", {step(X, 2): {step(X, 3)}, step(X, -2): {step(X, -3)}}
    # rule 3
    moves = set()
    for i in range(5):
        for d in (1, -1):
            a = view(g, i, d)
            if a[0] == 1 and a[4] == 0 and a[3] >= 1 and a[1] == a[3] - 1:
                X = p[i]
                moves.add((step(X, -d), step(X, -2*d)))
    if moves:
        if len(moves) > 1:
            raise Flag("rule 3 ambiguous %r" % (moves,))
        (u, v), = moves
        return "I", {u: {v}}
    M = max(g)
    big = [j for j in range(5) if g[j] == M]
    if len(big) == 1:
        j = big[0]
        # chain from p[j+1] going +1, or from p[j] going -1
        h1 = tuple(g[(j+1+t) % 5] for t in range(4)); c1 = [p[(j+1+t) % 5] for t in range(5)]
        h2 = tuple(g[(j-1-t) % 5] for t in range(4)); c2 = [p[(j-t) % 5] for t in range(5)]
        assert h2 == h1[::-1]
        if h1 < h2: h, c, d = h1, c1, 1
        elif h2 < h1: h, c, d = h2, c2, -1
        else: raise Flag("palindromic chain but not symmetric?")
        if h in LSHAPES:
            r = LSHAPES[h]; return "L", {c[r]: {step(c[r], d)}}
        if h == (0,0,0,1):
            return "blockcompl", {c[0]: {step(c[0], -d)}}
        if h[0] >= 1:
            return "R1", {c[0]: {step(c[0], d)}}
        if h[3] >= 1:
            return "R2", {c[4]: {step(c[4], -d)}}
        if not (h[1] < h[2]):
            raise Flag("S4 fails: %r" % (h,))
        return "R3", {c[3]: {step(c[3], -d)}}
    # tie, rigid
    cands = []
    for i in range(5):
        for d in (1, -1):
            a = view(g, i, d)
            if a[0] == M and a[4] >= 1:
                cands.append((a, i, d))
    if not cands:
        raise Flag("rule 5: no candidate")
    cands.sort()
    if len(cands) > 1 and cands[0][0] == cands[1][0]:
        raise Flag("rule 5: tie in views")
    a, i, d = cands[0]
    return "R5", {p[i]: {step(p[i], -d)}}

def in_L(pos, n):
    p, g = gaps(pos, n)
    M = max(g)
    if g.count(M) != 1: return False
    j = g.index(M)
    h1 = tuple(g[(j+1+t) % 5] for t in range(4))
    return h1 in LSHAPES or h1[::-1] in LSHAPES
