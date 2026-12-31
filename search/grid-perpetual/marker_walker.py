"""Two robots, two colours, phi = 1, common chirality, FSYNC, on the m x n grid:
a simulator of the model of Assemble/LuminousGridPerpetual.lean (assemblePerpChirality)
and a candidate algorithm with a *marker* and a *walker* (see
proof/grid-perpetual-chirality-theorem3.md).

Model: a robot sees its colour, the colour counts on its node, and the four neighbours
(wall, or colour counts).  The view is the least of the four rotated copies; the rule
gives a colour and a move in that frame; the scheduler picks a rotation realising the
least copy.  When several rotations realise it (a symmetric view) and the move is not
`stay`, the scheduler has a choice: the simulator reports it (the candidate never
needs it).

Directions 0 = N (row - 1), 1 = E, 2 = S, 3 = W; rotation k sends canonical direction
j to world direction j + k (clockwise)."""
import sys

VEC = [(-1, 0), (0, 1), (1, 0), (0, -1)]
WALL = 'W'


def nbr(m, n, p, d):
    q = (p[0] + VEC[d][0], p[1] + VEC[d][1])
    return q if 0 <= q[0] < m and 0 <= q[1] < n else None


def content(conf, q, k=2):
    c = [0] * k
    for (pos, col) in conf:
        if pos == q:
            c[col] += 1
    return tuple(c)


def key(cell):
    # walls are larger than nodes (Assemble/LuminousGrid.lean, GCell.lt)
    return (1, ()) if cell == WALL else (0, cell)


def canon(nb):
    copies = []
    for k in range(4):
        copies.append((tuple(key(nb[(j + k) % 4]) for j in range(4)), k))
    best = min(c for c, _ in copies)
    ks = [k for c, k in copies if c == best]
    can = tuple(nb[(j + ks[0]) % 4] for j in range(4))
    return can, ks


# ---------------------------------------------------------------------------
# the candidate rule, written relative to the walls and to the other robot; it is
# rotation equivariant, so it is a rule on the canonical views.
# returns (colour, direction or None) in the frame of `nb`.

def rule(own, self_c, nb):
    walls = [d for d in range(4) if nb[d] == WALL]
    occ = [d for d in range(4) if nb[d] != WALL and sum(nb[d]) > 0]
    tower = sum(self_c) >= 2
    if tower or len(occ) > 1 or any(sum(nb[d]) != 1 for d in occ):
        return (own, None)               # towers and anything unexpected: stay (never used)
    if not walls:
        if not occ:                      # free: the marker; stays, flips its colour
            return (1 - own, None)
        p = occ[0]
        oc = 0 if nb[p][0] else 1
        if own == 0 and oc == 1:         # V1: follow
            return (0, p)
        if own == 1 and oc == 0:         # V2: lead
            return (1, (p + 2) % 4)
        if own == 0 and oc == 0:         # S0: clockwise of the partner
            return (1, (p + 1) % 4)
        return (1, (p + 3) % 4)          # S1: counterclockwise of the partner
    if len(walls) == 1:
        w = walls[0]
        right, left, down = (w + 1) % 4, (w + 3) % 4, (w + 2) % 4
        if not occ:                      # lone walker on a side: clockwise, flips
            return (1 - own, right)
        p = occ[0]
        oc = 0 if nb[p][0] else 1
        rel = {down: 'down', left: 'left', right: 'right'}[p]
        tab = RULES_WALL.get((own, oc, rel))
        if tab is None:
            return (own, None)
        c, mv = tab
        return (c, {'down': down, 'left': left, 'right': right, 'stay': None}[mv])
    if len(walls) == 2 and (walls[1] - walls[0]) % 4 in (1, 3):
        # corner: walls w and w+1 (clockwise)
        w = walls[0] if (walls[1] - walls[0]) % 4 == 1 else walls[1]
        if not occ:
            c, mv = RULES_CORNER_ALONE[own]
            return (c, None if mv == 'stay' else (w + 2) % 4)
        p = occ[0]
        oc = 0 if nb[p][0] else 1
        rel = 'cw' if p == (w + 2) % 4 else 'ccw'   # cw: the next side, ccw: the side we came along
        tab = RULES_CORNER.get((own, oc, rel))
        if tab is None:
            return (own, None)
        c, mv = tab
        return (c, {'cw': (w + 2) % 4, 'ccw': (w + 3) % 4, 'stay': None}[mv])
    return (own, None)


# side views with the other robot: (own, other colour, where) -> (colour, move);
# frame: the wall is `up`, `right` is clockwise along the side.
RULES_WALL = {
    (1, 0, 'down'): (1, 'right'),   # arrival of the leader
    (1, 0, 'left'): (0, 'right'),   # split: the walker leaves
    (0, 1, 'right'): (0, 'down'),   # split: the marker steps in
    (0, 1, 'down'): (0, 'down'),    # meeting (1, 0): run inwards
    (0, 0, 'down'): (0, 'right'),   # meeting (0, 0): one step clockwise
    (1, 1, 'down'): (0, 'left'),    # meeting (1, 1): one step counterclockwise
}
RULES_CORNER_ALONE = {0: (1, 'cw'), 1: (0, 'stay')}
RULES_CORNER = {}


def step(m, n, conf, choices=None):
    out = []
    for (p, own) in conf:
        nb = [WALL if nbr(m, n, p, d) is None else content(conf, nbr(m, n, p, d)) for d in range(4)]
        can, ks = canon(nb)
        c, j = rule(own, content(conf, p), can)
        if j is None:
            out.append((p, c))
            continue
        if len(ks) > 1 and choices is not None:
            choices.append((p, own))
        d = (j + ks[0]) % 4
        q = nbr(m, n, p, d)
        out.append((q if q is not None else p, c))
    return out


def run(m, n, start, maxT=10 ** 6):
    conf = list(start)
    seen = {}
    hist = []
    choices = []
    t = 0
    while True:
        key_ = tuple(sorted(conf))
        if key_ in seen:
            t0 = seen[key_]
            cyc = hist[t0:]
            cov = {p for c in cyc for (p, _) in c}
            return t0, t - t0, cov, choices, hist
        seen[key_] = t
        hist.append(conf)
        conf = step(m, n, conf, choices)
        t += 1
        if t > maxT:
            return None


def show(m, n, conf):
    g = [['.'] * n for _ in range(m)]
    for (p, c) in conf:
        g[p[0]][p[1]] = 'ab'[c] if g[p[0]][p[1]] == '.' else 'T'
    return '\n'.join(''.join(r) for r in g)


if __name__ == '__main__':
    m, n = int(sys.argv[1]), int(sys.argv[2])
    y = int(sys.argv[3]) if len(sys.argv) > 3 else n // 2
    # a run heading north in column y: colour 1 ahead (row m-2), colour 0 behind (row m-1)
    start = [((m - 1, y), 0), ((m - 2, y), 1)]
    res = run(m, n, start)
    t0, per, cov, ch, hist = res
    print('pre-period', t0, 'period', per, 'covered', len(cov), 'of', m * n, 'choices', len(ch))
    missing = [(r, c) for r in range(m) for c in range(n) if (r, c) not in cov]
    print('missing', missing[:40])
    if '-v' in sys.argv:
        for t, c in enumerate(hist[:int(sys.argv[-1])]):
            print(t); print(show(m, n, c))
