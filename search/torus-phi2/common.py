"""Shared geometry for the phi = 2 searches (same conventions as t4.c).
Slots: 0..3 neighbour in direction d (0=E,1=N,2=W,3=S), 4..7 straight node at
distance 2 in direction d, 8..11 diagonal (1,1),(-1,1),(-1,-1),(1,-1).
The straight node at distance 2 is hidden (bit 0) when the neighbour is occupied."""
import itertools

DIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
SLOTS = [(1, 0), (0, 1), (-1, 0), (0, -1), (2, 0), (0, 2), (-2, 0), (0, -2),
         (1, 1), (-1, 1), (-1, -1), (1, -1)]
SLOTIDX = {xy: i for i, xy in enumerate(SLOTS)}


def view(cfg, p):
    """12-bit view of the robot at p in the plane configuration cfg (set of (x,y))."""
    v = 0
    for i, (dx, dy) in enumerate(SLOTS):
        if (p[0] + dx, p[1] + dy) in cfg:
            v |= 1 << i
    for d in range(4):
        if v >> d & 1:
            v &= ~(1 << (4 + d))
    return v


def isom(k, r):
    """Element of D4: optional reflection y->-y, then rotation by k*90 degrees."""
    def f(xy):
        x, y = xy
        if r:
            y = -y
        for _ in range(k):
            x, y = -y, x
        return (x, y)
    return f


D4 = [isom(k, r) for r in (0, 1) for k in range(4)]
C4 = D4[:4]


def tview(g, v):
    w = 0
    for i, xy in enumerate(SLOTS):
        if v >> i & 1:
            w |= 1 << SLOTIDX[g(xy)]
    return w


def move_options(v, d, G=D4):
    """Global moves the adversary can produce for a robot with view v whose
    rule, read in the frame where the view is v, says direction d."""
    return sorted({DIRS.index(g(DIRS[d])) for g in G if tview(g, v) == v})


def dist(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def canon_shape(pts, G=D4):
    best = None
    for g in G:
        q = [g(p) for p in pts]
        mx = min(x for x, _ in q); my = min(y for _, y in q)
        q = tuple(sorted((x - mx, y - my) for x, y in q))
        if best is None or q < best:
            best = q
    return best
