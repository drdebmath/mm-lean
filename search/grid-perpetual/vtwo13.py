"""Simulation of V^two_13 [Bramas2023Chirality, §5.2, Figs. 23-30] in the model of
Assemble/LuminousGridPerpetual.lean (phi = 2, common chirality, FSYNC, transparent robots,
towers allowed, designated start, one colour).

Offsets (row, col), row growing downwards.  Directions 0 = N, 1 = E, 2 = S, 3 = W.
Picture cells: 'R' robot, 'E' empty node, 'W' wall, 'A' wall or empty (hatched), '*' anything
(the paper's x: hidden behind a robot).  Cells not listed: '*'?  No -- in the paper's pictures
every one of the twelve nodes is drawn, so every rule lists all twelve.
A robot applies a picture in every rotation that fits its view; no fitting picture: idle.
Conflicting world moves are reported.
"""
import sys

OFFS = [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 1), (0, 2), (1, -1), (1, 0),
        (1, 1), (2, 0)]
VEC = [(-1, 0), (0, 1), (1, 0), (0, -1)]
N_, E_, S_, W_ = 0, 1, 2, 3


def rot_off(k, o):
    r, c = o
    for _ in range(k % 4):
        r, c = c, -r
    return (r, c)


def pic(rows):
    """rows: dict offset -> cell; checks that all twelve are given."""
    assert set(rows) == set(OFFS), sorted(set(OFFS) ^ set(rows))
    return rows


def rule(name, cells, move):
    return dict(name=name, cells=pic(cells), move=move)


R, E, W, A, X = 'R', 'E', 'W', 'A', '*'
RULES = [
    # Fig. 23: "<" moving East (tip, upper arm, lower arm)
    rule('23a', {(-2, 0): A, (-1, -1): A, (-1, 0): E, (-1, 1): R, (0, -2): A, (0, -1): A,
                 (0, 1): E, (0, 2): E, (1, -1): A, (1, 0): E, (1, 1): R, (2, 0): A}, E_),
    rule('23b', {(-2, 0): A, (-1, -1): A, (-1, 0): A, (-1, 1): A, (0, -2): A, (0, -1): E,
                 (0, 1): E, (0, 2): A, (1, -1): R, (1, 0): E, (1, 1): E, (2, 0): R}, E_),
    rule('23c', {(-2, 0): R, (-1, -1): R, (-1, 0): E, (-1, 1): E, (0, -2): A, (0, -1): E,
                 (0, 1): E, (0, 2): A, (1, -1): A, (1, 0): A, (1, 1): A, (2, 0): A}, E_),
    # Fig. 24: "L" moving West (corner, leading, upper)
    rule('24a', {(-2, 0): X, (-1, -1): E, (-1, 0): R, (-1, 1): A, (0, -2): X, (0, -1): R,
                 (0, 1): A, (0, 2): A, (1, -1): E, (1, 0): E, (1, 1): A, (2, 0): A}, W_),
    rule('24b', {(-2, 0): A, (-1, -1): E, (-1, 0): E, (-1, 1): R, (0, -2): A, (0, -1): E,
                 (0, 1): R, (0, 2): X, (1, -1): E, (1, 0): E, (1, 1): E, (2, 0): A}, W_),
    rule('24c', {(-2, 0): A, (-1, -1): A, (-1, 0): A, (-1, 1): A, (0, -2): E, (0, -1): E,
                 (0, 1): A, (0, 2): A, (1, -1): R, (1, 0): R, (1, 1): A, (2, 0): X}, W_),
    # Fig. 26: "<" turning at an East wall (tip, upper arm)
    rule('26a', {(-2, 0): A, (-1, -1): E, (-1, 0): E, (-1, 1): R, (0, -2): E, (0, -1): E,
                 (0, 1): E, (0, 2): W, (1, -1): E, (1, 0): E, (1, 1): R, (2, 0): E}, S_),
    rule('26b', {(-2, 0): A, (-1, -1): A, (-1, 0): A, (-1, 1): W, (0, -2): A, (0, -1): E,
                 (0, 1): W, (0, 2): W, (1, -1): R, (1, 0): E, (1, 1): W, (2, 0): R}, S_),
    # Fig. 28: "L" turning at a West wall
    rule('28a', {(-2, 0): A, (-1, -1): W, (-1, 0): E, (-1, 1): R, (0, -2): W, (0, -1): W,
                 (0, 1): R, (0, 2): X, (1, -1): W, (1, 0): E, (1, 1): E, (2, 0): A}, S_),
    rule('28b', {(-2, 0): X, (-1, -1): W, (-1, 0): R, (-1, 1): E, (0, -2): W, (0, -1): W,
                 (0, 1): E, (0, 2): A, (1, -1): W, (1, 0): A, (1, 1): A, (2, 0): A}, E_),
    # Fig. 30: "<" at a corner (tip, corner arm)
    rule('30a', {(-2, 0): E, (-1, -1): E, (-1, 0): E, (-1, 1): R, (0, -2): A, (0, -1): E,
                 (0, 1): E, (0, 2): W, (1, -1): E, (1, 0): E, (1, 1): R, (2, 0): W}, N_),
    rule('30b', {(-2, 0): R, (-1, -1): R, (-1, 0): E, (-1, 1): W, (0, -2): A, (0, -1): E,
                 (0, 1): W, (0, 2): W, (1, -1): W, (1, 0): W, (1, 1): W, (2, 0): W}, W_),
]
# 26b: the nodes (0,2) beyond a wall at distance one are walls too; drawn black/absent in the
# picture.  (In the paper's picture of 26b the east column is black and (0,2) is not drawn.)


def view(m, n, conf, p):
    v = {}
    for o in OFFS:
        q = (p[0] + o[0], p[1] + o[1])
        if not (0 <= q[0] < m and 0 <= q[1] < n):
            v[o] = 'W'
            continue
        k = sum(1 for pos in conf if pos == q)
        v[o] = 'E' if k == 0 else ('R' if k == 1 else 'T')
    return v


def fits(cons, val):
    if cons == '*':
        return True
    if cons == 'A':
        return val in ('W', 'E')
    return cons == val


def matches(r, v, k):
    return all(fits(r['cells'][o], v[rot_off(k, o)]) for o in OFFS)


USED = {}


def act(m, n, conf, i):
    p = conf[i]
    v = view(m, n, conf, p)
    res = set()
    names = []
    for r in RULES:
        for k in range(4):
            if matches(r, v, k):
                res.add((r['move'] + k) % 4)
                names.append((r['name'], k))
    if len(res) > 1:
        raise ValueError('conflict %s at %s: %s' % (conf, p, names))
    for nm in names:
        USED[nm[0]] = USED.get(nm[0], 0) + 1
    if not res:
        return p
    d = res.pop()
    q = (p[0] + VEC[d][0], p[1] + VEC[d][1])
    if not (0 <= q[0] < m and 0 <= q[1] < n):
        return p
    return q


def step(m, n, conf):
    new = tuple(act(m, n, conf, i) for i in range(len(conf)))
    # exclusivity checks
    if len(set(new)) < len(new):
        raise ValueError('tower %s -> %s' % (conf, new))
    for i in range(3):
        for j in range(3):
            if i != j and new[i] == conf[j] and new[j] == conf[i]:
                raise ValueError('swap %s -> %s' % (conf, new))
    return tuple(sorted(new))


def run(m, n, start):
    conf = tuple(sorted(start))
    seen = {}
    hist = []
    t = 0
    while conf not in seen:
        seen[conf] = t
        hist.append(conf)
        conf = step(m, n, conf)
        t += 1
    t0 = seen[conf]
    cyc = hist[t0:]
    covered = {p for c in cyc for p in c}
    return ('ok' if len(covered) == m * n else 'miss', t0, len(cyc), m * n - len(covered), hist)


def show(m, n, conf):
    return '\n'.join(''.join('R' if (r, c) in conf else '.' for c in range(n)) for r in range(m))


def paper_start(m, n):
    # "<" in the top-left corner: tip (1,0), arms (0,1), (2,1)
    return ((1, 0), (0, 1), (2, 1))


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    bad = []
    for m in range(3, N + 1):
        for n in range(3, N + 1):
            try:
                res = run(m, n, paper_start(m, n))
            except ValueError as e:
                bad.append((m, n, 'error', str(e)[:300]))
                continue
            if res[0] != 'ok':
                bad.append((m, n) + res[:4])
            else:
                print(m, n, 'ok pre', res[1], 'period', res[2])
    print('bad', len(bad))
    for b in bad[:60]:
        print(b)
    print('used', sorted(USED.items()))
