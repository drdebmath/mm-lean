"""FSYNC, phi = 1, no chirality, towers allowed: luminous robots on an m x n grid (Nagahama-Ooshita-Inoue
model).  Colours are 0..C-1.

A configuration is a sorted tuple of (row, col, colour).  The view of a robot is
    (own colour, M(self), M(N), M(E), M(S), M(W))
where M(x) is the tuple of colour counts on node x (length C), or None if x is outside the grid.  The robot
cannot tell which of the 8 rotated/reflected versions is the true one; the canonical view is the minimum
version.  An action is (new colour, d) with d in {0 = stay, 1..4 = the 4 neighbours in the canonical frame}.
It is deterministic iff every frame realising the canonical view maps d to the same real direction.
"""
DIRS = [(0, 0), (-1, 0), (0, 1), (1, 0), (0, -1)]          # stay, N, E, S, W (world)
# the 8 symmetries as permutations of the neighbour indices 0..3 (N,E,S,W): local i -> world g[i]
SYMS = [tuple((i + k) % 4 for i in range(4)) for k in range(4)] + \
       [tuple((k - i) % 4 for i in range(4)) for k in range(4)]
NONE_KEY = (99,)


def occ(conf, C):
    M = {}
    for r, c, k in conf:
        M.setdefault((r, c), [0] * C)[k] += 1
    return {p: tuple(v) for p, v in M.items()}


def view_of(M, r, c, own, m, n, C):
    """returns canonical view and the list of frames (as tuples g) realising it"""
    zero = (0,) * C
    cells = []
    for d in range(1, 5):
        rr, cc = r + DIRS[d][0], c + DIRS[d][1]
        if 0 <= rr < m and 0 <= cc < n:
            cells.append(M.get((rr, cc), zero))
        else:
            cells.append(None)
    keys = [NONE_KEY if x is None else x for x in cells]
    best = None; frames = []
    for g in SYMS:
        v = tuple(keys[g[i]] for i in range(4))
        if best is None or v < best:
            best = v; frames = [g]
        elif v == best:
            frames.append(g)
    return (own, M[(r, c)]) + best, frames


def actions(view, C):
    """deterministic, valid actions of a canonical view (frames: any realisation gives the same set)"""
    own, me = view[0], view[1]
    nb = view[2:]
    # stabiliser of the canonical view: symmetries g with nb[g[i]] == nb[i] for all i
    stab = [g for g in SYMS if all(nb[g[i]] == nb[i] for i in range(4))]
    acts = []
    for k in range(C):
        acts.append((k, 0))
        for d in range(1, 5):
            if nb[d - 1] == NONE_KEY:
                continue
            if len({g[d - 1] for g in stab}) == 1:
                acts.append((k, d))
    return acts


def actions_amb(view, C):
    """all valid actions including ambiguous ones (adversary resolves among the orbit)"""
    nb = view[2:]
    stab = [g for g in SYMS if all(nb[g[i]] == nb[i] for i in range(4))]
    acts = []
    seen = set()
    for k in range(C):
        acts.append((k, 0))
        for d in range(1, 5):
            if nb[d - 1] == NONE_KEY:
                continue
            orb = frozenset(g[d - 1] for g in stab)
            if (k, orb) in seen:
                continue
            seen.add((k, orb)); acts.append((k, d))
    return acts


def step(conf, table, m, n, C, newview=None):
    """one FSYNC round with a deterministic table (dict view -> action).
    returns (newconf, enabled, used_views) or ('NEW', view) if a view is missing."""
    M = occ(conf, C)
    out = []; enabled = False; used = []
    for r, c, k in conf:
        v, fr = view_of(M, r, c, k, m, n, C)
        a = table.get(v)
        if a is None:
            return ('NEW', v)
        used.append(v)
        nk, d = a
        if d == 0:
            q = (r, c)
        else:
            w = fr[0][d - 1]          # world neighbour index
            q = (r + DIRS[w + 1][0], c + DIRS[w + 1][1])
        if nk != k or d != 0:
            enabled = True
        out.append((q[0], q[1], nk))
    return tuple(sorted(out)), enabled, used


def simulate(init, table, m, n, C, maxsteps=None, full=False):
    """returns (status, info, used_views).  status in OK / NEW / LOOP / STOP / LONG
    (full=True: also returns the visited set and the final configuration)"""
    r = _simulate(init, table, m, n, C, maxsteps)
    return r if full else r[:3]


def _simulate(init, table, m, n, C, maxsteps=None):
    conf = tuple(sorted(init))
    vis = {(r, c) for r, c, _ in conf}
    seen = {conf}
    used = set()
    maxsteps = maxsteps or 30 * m * n + 200
    for t in range(maxsteps):
        res = step(conf, table, m, n, C)
        if res[0] == 'NEW':
            return 'NEW', res[1], used, vis, conf
        nconf, en, u = res
        used.update(u)
        if not en:
            return ('OK' if len(vis) == m * n else 'STOP'), t, used, vis, conf
        conf = nconf
        vis.update((r, c) for r, c, _ in conf)
        if conf in seen:
            return 'LOOP', t, used, vis, conf
        seen.add(conf)
    return 'LONG', maxsteps, used, vis, conf
