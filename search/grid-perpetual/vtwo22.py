"""Simulation of V^two_22 [Bramas2023Chirality, §5.1, Figs. 14-22] in the model of
Assemble/LuminousGridPerpetual.lean (phi = 2, common chirality, FSYNC, transparent robots,
towers allowed, designated start).

Offsets are (row, col) with row growing downwards.  Directions: 0 = N, 1 = E, 2 = S, 3 = W.
The rotation k turns the offset (r, c) clockwise k quarter turns: (r, c) -> (c, -r).

Each rule is a picture of the paper: the robot's colour, constraints on the twelve nodes at
distance one or two ('W' wall, 'E' empty node, 'A' any of the two, 'F'/'L' a robot of that
colour; nodes not listed are 'A'), the move as drawn (a direction or None) and the new colour.
A robot applies the rule in every rotation of the picture that fits its view (the paper's
rules are well-defined: no view fits two pictures with different world moves; this is checked
on every view reached).  No fitting rule: the robot stays.
"""
import itertools, sys

OFFS = [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 1), (0, 2), (1, -1), (1, 0),
        (1, 1), (2, 0)]
VEC = [(-1, 0), (0, 1), (1, 0), (0, -1)]
N_, E_, S_, W_ = 0, 1, 2, 3


def rot_off(k, o):
    r, c = o
    for _ in range(k % 4):
        r, c = c, -r
    return (r, c)


def wcol():  # wall column on the west, distance one
    return {(-1, -1): 'W', (0, -1): 'W', (1, -1): 'W'}


def srow():
    return {(1, -1): 'W', (1, 0): 'W', (1, 1): 'W'}


def ecol():
    return {(-1, 1): 'W', (0, 1): 'W', (1, 1): 'W'}


def nrow():
    return {(-1, -1): 'W', (-1, 0): 'W', (-1, 1): 'W'}


def P(**kw):
    return kw


def rule(name, col, cells, move, newcol=None):
    return dict(name=name, col=col, cells=cells, move=move, newcol=newcol or col)


E = 'E'
RULES = [
    # Fig. 14: the leader moves away from the follower (picture: F to the east, move W)
    rule('14a', 'L', {(0, 2): 'F', (0, 1): E, (0, -1): E, (-1, -1): E, (-1, 0): E, (-1, 1): E,
                      (1, -1): E, (1, 0): E, (1, 1): E}, W_),
    rule('14b', 'L', {(0, 1): 'F', (0, -1): E, (-1, -1): E, (-1, 0): E, (-1, 1): E,
                      (1, -1): E, (1, 0): E, (1, 1): E}, W_),
    rule('14c', 'L', {**nrow(), (0, 2): 'F', (0, 1): E, (0, -1): E, (0, -2): E,
                      (1, -1): E, (1, 0): E, (1, 1): E}, W_),
    rule('14d', 'L', {**srow(), (0, 1): 'F', (0, -1): E, (0, -2): E,
                      (-1, -1): E, (-1, 0): E, (-1, 1): E}, W_),
    # Fig. 15: the follower follows (picture: L to the west, move W)
    rule('15a', 'F', {(0, -2): 'L', (0, -1): E}, W_),
    rule('15b', 'F', {(0, -1): 'L', (-1, -1): E, (-1, 0): E}, W_),
    # Fig. 16: at a wall (west), gap 2: right (N); gap 1: left (S)
    rule('16a', 'L', {**wcol(), (0, 2): 'F', (0, 1): E, (-1, 0): E, (-1, 1): E,
                      (1, 0): E, (1, 1): E}, N_),
    rule('16b', 'L', {**wcol(), (0, 1): 'F', (0, 2): E, (-1, 0): E, (-1, 1): E,
                      (1, 0): E, (1, 1): E}, S_),
    # Fig. 17: completing a right turn
    rule('17a', 'F', {(-1, -1): 'L', (0, -1): E, (0, -2): 'W', (-1, 0): E, (-1, 1): E,
                      (0, 1): E, (0, 2): E, (1, -1): E, (1, 0): E, (1, 1): E}, W_),
    rule('17b', 'L', {**wcol(), (1, 1): 'F', (0, 1): E, (0, 2): E, (1, 0): E, (2, 0): E}, E_),
    rule('17c', 'F', {**wcol(), (-1, 1): 'L', (-1, 0): E, (0, 1): E, (0, 2): E, (1, 0): E,
                      (1, 1): E}, N_),
    # Fig. 18: completing a left turn
    rule('18a', 'L', {**wcol(), (-1, 0): 'F', (-1, 1): E, (0, 1): E}, E_),
    rule('18b', 'F', {**wcol(), (1, 1): 'L', (0, 1): E, (1, 0): E}, S_),
    rule('18c', 'L', {(-1, -1): 'F', (0, -2): 'W', (0, -1): E, (-1, 0): E, (-1, 1): E,
                      (0, 1): E}, E_),
    # Fig. 19: corner, adjacent
    rule('19a', 'L', {**srow(), (0, 1): 'F', (0, -1): E, (0, -2): 'W', (-1, -1): E,
                      (-1, 0): E, (-1, 1): E}, W_, 'F'),
    rule('19b', 'F', {**wcol(), (1, 0): 'W', (1, 1): 'W', (0, 1): 'F', (-1, 0): E,
                      (-1, 1): E, (0, 2): E}, N_),
    rule('19c', 'F', {**srow(), (0, -1): 'F', (0, -2): 'W', (-1, -1): E, (-1, 0): E,
                      (-1, 1): E, (0, 1): E}, N_, 'L'),
    # Fig. 21: corner, gap 2
    rule('21a', 'L', {**srow(), (0, -2): 'F', (0, -1): E, (0, 1): E, (0, 2): 'W',
                      (-1, -1): E, (-1, 0): E, (-1, 1): E}, E_, 'F'),
    rule('21b', 'F', {**srow(), (0, 2): 'F', (0, 1): E, (0, -1): E, (-1, -1): E,
                      (-1, 0): E, (-1, 1): E}, N_, 'L'),
    rule('21c', 'F', {**srow(), **ecol(), (0, -2): 'F', (0, -1): E, (-1, -1): E,
                      (-1, 0): E}, N_),
    # Fig. 22: special cases
    rule('22a', 'L', {**wcol(), (1, 0): 'W', (1, 1): 'W', (0, 1): 'F', (0, 2): E,
                      (-1, 0): E, (-1, 1): E}, N_),
    rule('22b', 'L', {**wcol(), (0, 1): 'F', (0, 2): 'W', (-1, 0): E, (-1, 1): E,
                      (1, 0): E, (1, 1): E}, N_),
    rule('22c', 'L', {**ecol(), (1, -1): 'W', (1, 0): 'W', (-2, 0): 'W', (0, -2): 'W',
                      (-1, -1): 'F', (0, -1): E, (-1, 0): E}, N_),
]


def view(m, n, conf, p):
    v = {}
    for o in OFFS:
        q = (p[0] + o[0], p[1] + o[1])
        if not (0 <= q[0] < m and 0 <= q[1] < n):
            v[o] = 'W'
            continue
        cs = [c for (pos, c) in conf if pos == q]
        v[o] = 'E' if not cs else (cs[0] if len(cs) == 1 else 'X')
    return v


def fits(cons, val):
    if cons == 'A':
        return val in ('W', 'E')
    return cons == val


def matches(r, col, v, k):
    if r['col'] != col:
        return False
    for o in OFFS:
        c = r['cells'].get(o, 'A')
        if not fits(c, v[rot_off(k, o)]):
            return False
    return True


USED = {}


def act(m, n, conf, i):
    p, col = conf[i]
    v = view(m, n, conf, p)
    res = set()
    names = []
    for r in RULES:
        for k in range(4):
            if matches(r, col, v, k):
                d = None if r['move'] is None else (r['move'] + k) % 4
                res.add((d, r['newcol']))
                names.append((r['name'], k))
    if len(res) > 1:
        raise ValueError('conflict %s at %s: %s' % (conf, p, names))
    for nm in names:
        USED[nm[0]] = USED.get(nm[0], 0) + 1
    if not res:
        return (p, col), None
    d, nc = res.pop()
    if d is None:
        return (p, nc), names
    q = (p[0] + VEC[d][0], p[1] + VEC[d][1])
    if not (0 <= q[0] < m and 0 <= q[1] < n):
        q = p
    return (q, nc), names


def step(m, n, conf):
    return tuple(act(m, n, conf, i)[0] for i in range(len(conf)))


def run(m, n, start, maxT=200000):
    conf = tuple(start)
    seen = {}
    hist = []
    t = 0
    while conf not in seen:
        seen[conf] = t
        hist.append(conf)
        if conf[0][0] == conf[1][0]:
            return ('tower', t, hist)
        conf = step(m, n, conf)
        t += 1
    t0 = seen[conf]
    cyc = hist[t0:]
    covered = {p for c in cyc for (p, _) in c}
    return ('ok' if len(covered) == m * n else 'miss', t0, len(cyc), m * n - len(covered), hist)


def show(m, n, conf):
    rows = []
    for r in range(m):
        s = ''
        for c in range(n):
            cs = [col for (pos, col) in conf if pos == (r, c)]
            s += cs[0] if len(cs) == 1 else ('.' if not cs else '*')
        rows.append(s)
    return '\n'.join(rows)


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    startname = sys.argv[2] if len(sys.argv) > 2 else 'paper'
    bad = []
    for m in range(2, N + 1):
        for n in range(2, N + 1):
            if startname == 'paper':  # Fig. 22a: L in the bottom-left corner, F east of it
                st = (((m - 1, 0), 'L'), ((m - 1, 1), 'F'))
            else:
                st = eval(startname)
            try:
                res = run(m, n, st)
            except ValueError as e:
                bad.append((m, n, 'conflict', str(e)[:200]))
                continue
            if res[0] != 'ok':
                bad.append((m, n) + res[:4])
            else:
                print(m, n, 'ok pre', res[1], 'period', res[2])
    print('bad', len(bad))
    for b in bad[:40]:
        print(b)
    print('used', sorted(USED.items()))
