"""V^two_22 in the form used by Lean (Theorems/GridPerpetualVTwo22.lean): views are functions on the
twelve indices of `offs`; the other robot is located (`robIdx`), the view is turned so that it sits at
a canonical index (gap one: 2 = (-1,0); gap two: 0 = (-2,0); diagonal: 3 = (-1,1)), and the table
`Rcore` (generated from the pictures of vtwo22.py) gives the new colour and the move in that frame.
Plus the 3x3 patch (two rules for two robots of colour L, which never meet elsewhere).
Checks: same moves as the picture semantics on every view reached; every admitted grid 2..N."""
import sys, itertools
from vtwo22 import OFFS, VEC, RULES, rot_off, view, run as run_pic, step as step_pic

IDX = {o: i for i, o in enumerate(OFFS)}
def perm(k, i): return IDX[rot_off(k, OFFS[i])]
CANON = {1: 2, 2: 0, 3: 3}          # class -> canonical index (1 gap one, 2 gap two, 3 diagonal)
def clsOf(i):
    a, b = OFFS[i]
    return 3 if a != 0 and b != 0 else abs(a) + abs(b)
def dirOf(i):
    c = clsOf(i)
    return [k for k in range(4) if perm(k, CANON[c]) == i][0]
DIRIDX = {0: 2, 1: 6, 2: 9, 3: 5}

# Rcore table: (own, cls, oc) -> list of (constraints on indices, newcol, move dir in canonical frame)
TABLE = {}
for r in RULES:
    oth = [o for o, v in r['cells'].items() if v in ('F', 'L')]
    assert len(oth) == 1
    o = oth[0]; oc = r['cells'][o]
    c = clsOf(IDX[o])
    k = [k for k in range(4) if rot_off(k, o) == OFFS[CANON[c]]][0]
    cons = {}
    for oo, v in r['cells'].items():
        if oo == o or v == 'A': continue
        cons[IDX[rot_off(k, oo)]] = v
    mv = None if r['move'] is None else (r['move'] + k) % 4
    TABLE.setdefault((r['col'], c, oc), []).append((r['name'], cons, r['newcol'], mv))
# the 3x3 patch
TABLE.setdefault(('L', 1, 'L'), []).append(('P1', {9: 'W'}, 'L', 3))
TABLE.setdefault(('L', 3, 'L'), []).append(('P2', {9: 'W', 5: 'W'}, 'L', 0))

def rcore(own, c, v):
    for (nm, cons, nc, mv) in TABLE.get((own, c, v[CANON[c]]), []):
        if all(v[i] == val for i, val in cons.items()):
            return nc, mv, nm
    return own, None, None

def rv(own, g):
    robs = [i for i in range(12) if g[i] in ('F', 'L', 'X')]
    if len(robs) != 1: return own, None, None
    j = robs[0]; k = dirOf(j); c = clsOf(j)
    v = [g[perm(k, i)] for i in range(12)]
    nc, mv, nm = rcore(own, c, v)
    return nc, (None if mv is None else (mv + k) % 4), nm

def step(m, n, conf):
    out = []
    for (p, col) in conf:
        vw = view(m, n, conf, p)
        g = [vw[o] for o in OFFS]
        nc, d, nm = rv(col, g)
        q = p
        if d is not None:
            qq = (p[0] + VEC[d][0], p[1] + VEC[d][1])
            if 0 <= qq[0] < m and 0 <= qq[1] < n: q = qq
        out.append((q, nc))
    return tuple(out)

def run(m, n, start):
    conf = tuple(start); seen = {}; hist = []; t = 0
    while conf not in seen:
        seen[conf] = t; hist.append(conf)
        if conf[0][0] == conf[1][0]: return ('tower', t)
        if conf[0][1] == conf[1][1] == 'L' and (m, n) != (3, 3): return ('LL', t)
        nxt = step(m, n, conf)
        if (m, n) != (3, 3) and nxt != step_pic(m, n, conf):
            return ('differs', t, conf)
        conf = nxt; t += 1
    t0 = seen[conf]; cyc = hist[t0:]
    cov = {p for c in cyc for (p, _) in c}
    return ('ok' if len(cov) == m * n else 'miss', t0, len(cyc), m * n - len(cov))

def start(m, n):
    if m >= 4: return (((m - 3, 1), 'L'), ((m - 1, 1), 'F'))
    if n >= 4: return (((m - 2, n - 3), 'L'), ((m - 2, n - 1), 'F'))
    if (m, n) == (3, 3): return (((1, 1), 'L'), ((0, 0), 'L'))
    if (m, n) == (2, 2): return (((1, 0), 'L'), ((0, 1), 'F'))
    return (((0, 0), 'L'), ((0, 1), 'F'))

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    bad = 0
    for m in range(2, N + 1):
        for n in range(2, N + 1):
            r = run(m, n, start(m, n))
            if r[0] != 'ok' or r[1] != 0:
                bad += 1; print(m, n, r)
    print('bad', bad)
    for key in sorted(TABLE): print(key, [(t[0], t[1], t[2], t[3]) for t in TABLE[key]])
