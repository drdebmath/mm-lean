"""Simulator for two robots with two colours on a grid (FSYNC, phi = 1, common chirality,
towers allowed): the model assembleChirality, in the relational view codes of
search/grid-perpetual/theorem3_thin.c (copied here so that this directory is self-contained).

View (wt, rel, own, oc):
  wt  : 0 open, 1 side (frame: up = wall, right = clockwise), 2 corner
  rel : 0 alone, 1 tower, other robot a neighbour: open 2 (at p); side 2 below (opposite the
        wall), 3 on the left (counterclockwise along the wall), 4 on the right (clockwise);
        corner 2 on the clockwise neighbour, 3 on the counterclockwise neighbour
  own, oc : the robot's colour, the other robot's colour (0 when alone)
Action (colour, move): open, other at p: 0 stay, 1..4 = p, p+1, p+2, p+3 (quarters clockwise);
  side: 0 stay, 1 right (clockwise), 2 down, 3 left; corner: 0 stay, 1 cw, 2 ccw.
At a symmetric view (open alone, open tower) only "stay" is allowed (restriction R1), so every
run is deterministic.  Directions: 0 north, 1 east, 2 south, 3 west; rows grow southwards.
A configuration is (r0, c0, col0, r1, c1, col1)."""
DR = (-1, 0, 1, 0); DC = (0, 1, 0, -1)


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
    assert nw == 2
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


def step(m, n, x, T, used=None):
    """one round; a view outside T means: stay, keep the colour"""
    y = list(x)
    for i in range(2):
        v, an = view(m, n, x, i)
        if used is not None: used.add(v)
        if v not in T: continue
        col, mv = T[v]
        y[3 * i + 2] = col
        d = wdir(v, an, mv)
        if d >= 0:
            nr, nc = x[3 * i] + DR[d], x[3 * i + 1] + DC[d]
            if 0 <= nr < m and 0 <= nc < n:
                y[3 * i], y[3 * i + 1] = nr, nc
    return tuple(y)


def run(m, n, x, T, limit=None, used=None, trace=None):
    """returns (status, rounds, final configuration, set of visited nodes):
    'ok' the run reaches a configuration that never changes and every node was occupied;
    'nocover' it stops with a node never occupied; 'loop' it does not stop within the limit."""
    if limit is None: limit = 8 * (m + n) * (m + n) + 100
    vis = set()
    for t in range(limit):
        vis.add((x[0], x[1])); vis.add((x[3], x[4]))
        if trace is not None: trace.append(x)
        y = step(m, n, x, T, used)
        if y == x:
            return ('ok' if len(vis) == m * n else 'nocover'), t, x, vis
        x = y
    return 'loop', limit, x, vis


def parse(s):
    T = {}
    for e in s.strip().strip(';').split(';'):
        a = [int(z) for z in e.split(',')]
        T[tuple(a[:4])] = (a[4], a[5])
    return T


def show(T):
    return ';'.join('%d,%d,%d,%d,%d,%d' % (k + T[k]) for k in sorted(T))
