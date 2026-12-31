"""Fast relational simulator for the two-robot, two-colour tables of search/grid-perpetual
(views and action codes exactly as in theorem3_thin.c / theorem3_verify.py).
Restriction R1 (symmetric views -> stay) is built in, so a run is deterministic.
A configuration is (r0, c0, col0, r1, c1, col1)."""
DR = (-1, 0, 1, 0); DC = (0, 1, 0, -1)

# theorem3_thin_verify.py NEW_EXCL (the 25-view exclusive table)
NEW_EXCL = {
    (0, 0, 0, 0): (1, 0),
    (0, 2, 0, 0): (1, 2), (0, 2, 0, 1): (0, 2), (0, 2, 1, 0): (1, 4), (0, 2, 1, 1): (1, 2),
    (1, 0, 0, 0): (0, 1), (1, 0, 1, 0): (1, 3),
    (1, 2, 0, 0): (0, 2), (1, 2, 0, 1): (0, 3), (1, 2, 1, 0): (0, 0), (1, 2, 1, 1): (1, 1),
    (1, 3, 0, 0): (1, 0), (1, 3, 0, 1): (0, 1), (1, 3, 1, 0): (0, 2), (1, 3, 1, 1): (1, 2),
    (1, 4, 0, 1): (0, 1), (1, 4, 1, 0): (1, 3),
    (2, 0, 0, 0): (1, 2), (2, 0, 1, 0): (0, 1),
    (2, 2, 0, 0): (0, 0), (2, 2, 0, 1): (0, 1), (2, 2, 1, 1): (1, 1),
    (2, 3, 0, 0): (0, 1), (2, 3, 0, 1): (0, 1), (2, 3, 1, 0): (0, 1),
}


def view(m, n, x, i):
    r, c, own = x[3 * i], x[3 * i + 1], x[3 * i + 2]
    j = 1 - i
    rj, cj, oc = x[3 * j], x[3 * j + 1], x[3 * j + 2]
    walls = [not (0 <= r + DR[d] < m and 0 <= c + DC[d] < n) for d in range(4)]
    nw = sum(walls)
    tower = (rj == r and cj == c)
    od = -1
    for d in range(4):
        if rj == r + DR[d] and cj == c + DC[d]:
            od = d
    if nw == 0:
        if tower: return (0, 1, own, oc), 0
        if od < 0: return (0, 0, own, 0), 0
        return (0, 2, own, oc), od
    if nw == 1:
        w = walls.index(True)
        if tower: return (1, 1, own, oc), w
        if od < 0: return (1, 0, own, 0), w
        return (1, 2 if od == (w + 2) % 4 else 3 if od == (w + 3) % 4 else 4, own, oc), w
    w = [d for d in range(4) if walls[d] and walls[(d + 1) % 4]][0]
    if tower: return (2, 1, own, oc), w
    if od < 0: return (2, 0, own, 0), w
    return (2, 2 if od == (w + 2) % 4 else 3, own, oc), w


def wdir(v, anchor, mv):
    wt, rel = v[0], v[1]
    if mv == 0: return -1
    if wt == 0:
        if rel < 2: return -1
        return (anchor + mv - 1) % 4
    if wt == 1: return (anchor + mv) % 4
    return (anchor + mv + 1) % 4


def step(m, n, x, T, undef=None):
    y = list(x)
    for i in range(2):
        v, an = view(m, n, x, i)
        if v not in T:
            if undef is not None: undef.add(v)
            continue
        col, mv = T[v]
        y[3 * i + 2] = col
        d = wdir(v, an, mv)
        if d >= 0:
            nr, nc = x[3 * i] + DR[d], x[3 * i + 1] + DC[d]
            if 0 <= nr < m and 0 <= nc < n:
                y[3 * i], y[3 * i + 1] = nr, nc
    return tuple(y)


def canon(x):
    a, b = x[:3], x[3:]
    return x if a <= b else b + a


def is_bad(x, y):
    """tower in y, or an edge swap x -> y"""
    if y[0] == y[3] and y[1] == y[4]: return True
    if (y[0], y[1]) == (x[3], x[4]) and (y[3], y[4]) == (x[0], x[1]) and (x[0], x[1]) != (x[3], x[4]): return True
    return False


class Grid:
    """memoised outcome of the run from each configuration on one m x n grid:
    'ok' (reaches a covering cycle, exclusive all the way), 'excl' (tower or swap on the way),
    'nocover' (the cycle misses a node)."""
    def __init__(self, m, n, T, excl=True):
        self.m, self.n, self.T, self.excl = m, n, T, excl
        self.res = {}
        self.undef = set()

    def outcome(self, x):
        x = canon(x)
        path = []; idx = {}
        while x not in self.res and x not in idx:
            idx[x] = len(path); path.append(x)
            y = canon(step(self.m, self.n, x, self.T, self.undef))
            if self.excl and is_bad(x, y):
                out = 'excl'
                for z in path: self.res[z] = out
                return out
            x = y
        if x in self.res:
            out = self.res[x]
        else:
            cyc = path[idx[x]:]
            cov = set()
            for z in cyc:
                cov.add((z[0], z[1])); cov.add((z[3], z[4]))
            out = 'ok' if len(cov) == self.m * self.n else 'nocover'
        for z in path: self.res[z] = out
        return out
