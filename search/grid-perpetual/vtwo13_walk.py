"""Checks the walk of V^two_13 used in the Lean proof (m >= 4 rows, n >= 3 columns), robot by
robot (labelled), and prints, for every transition and every robot, the relative indices of the
two others, the box of wall patterns met, and the move.  Uses vtwo13.py."""
import vtwo13 as V

OFFS = V.OFFS


def A(r, c): return ((r + 1, c), (r, c + 1), (r + 2, c + 1))
def B(r, c): return ((r + 1, c - 1), (r, c), (r + 1, c))
def X1(r): return ((r + 2, 0), (r, 1), (r + 1, 0))
def psi(m, n, s): return tuple((m - 1 - x, n - 1 - y) for (x, y) in s)


def lstep(m, n, s):
    return tuple(V.act(m, n, s, i) for i in range(3))


def rel(p, q):
    o = (q[0] - p[0], q[1] - p[1])
    return OFFS.index(o) if o in OFFS else None


def bits(m, n, p):
    return (min(p[0], 2), min(m - 1 - p[0], 2), min(p[1], 2), min(n - 1 - p[1], 2))


def mvOf(p, q):
    if p == q: return 'stay'
    d = (q[0] - p[0], q[1] - p[1])
    return V.VEC.index(d)


INFO = {}


def record(name, m, n, s, t):
    for i in range(3):
        others = [s[j] for j in range(3) if j != i]
        key = (name, i, rel(s[i], others[0]), rel(s[i], others[1]), mvOf(s[i], t[i]))
        INFO.setdefault(key, set()).add(bits(m, n, s[i]))


def expect(name, m, n, s, t):
    u = lstep(m, n, s)
    assert u == t, (name, m, n, s, u, t)
    record(name, m, n, s, t)


for m in range(4, 16):
    for n in range(4, 16):
        for r in range(0, m - 2):
            for c in range(0, n - 2):
                expect('E1', m, n, A(r, c), A(r, c + 1))
            if r + 4 <= m:
                expect('T1', m, n, A(r, n - 2), B(r + 1, n - 1))
        for r in range(1, m - 2):
            for c in range(2, n):
                expect('E2', m, n, B(r, c), B(r, c - 1))
            expect('T2', m, n, B(r, 1), X1(r))
            a = A(r, 0)
            expect('T3', m, n, X1(r), (a[2], a[1], a[0]))
        p = psi(m, n, A(0, 0))
        expect('T4', m, n, A(m - 3, n - 2), (p[2], p[0], p[1]))
        # and the run from A(0,0) is the walk: period check via full simulation
        res = V.run(m, n, A(0, 0))
        assert res[0] == 'ok'

for n in range(3, 16):
    m = 3
    for c in range(0, n - 2):
        expect('E1', m, n, A(0, c), A(0, c + 1))
    a = A(0, n - 2)
    c1 = ((1, n - 2), (1, n - 1), (2, n - 2))
    expect('K1', m, n, a, c1)
    c2 = ((1, n - 1), (0, n - 1), (2, n - 2))
    expect('K2', m, n, c1, c2)
    p = psi(m, n, A(0, 0))
    expect('K3', m, n, c2, (p[0], p[2], p[1]))
    assert V.run(m, n, A(0, 0))[0] == 'ok'

for k in sorted(INFO, key=str):
    bs = INFO[k]
    box = tuple((min(b[i] for b in bs), max(b[i] for b in bs)) for i in range(4))
    # every pattern of the box gives the same move?
    import itertools
    print(k, 'box', box, 'n', len(bs))
print('walk ok')


def lean_facts():
    names = ['b.1.val', 'b.2.1.val', 'b.2.2.1.val', 'b.2.2.2.val']
    out = []
    for k in sorted(INFO, key=str):
        name, i, j1, j2, mv = k
        bs = INFO[k]
        box = [(min(b[t] for b in bs), max(b[t] for b in bs)) for t in range(4)]
        conds = []
        for t, (lo, hi) in enumerate(box):
            if lo == hi:
                conds.append('%s = %d' % (names[t], lo))
            else:
                if lo > 0:
                    conds.append('%d ≤ %s' % (lo, names[t]))
                if hi < 2:
                    conds.append('%s ≤ %d' % (names[t], hi))
        o = lambda j: 'none' if j is None else '(some %d)' % j
        res = '.stay' if mv == 'stay' else '.step %d' % mv
        out.append('lemma f%s%d : ∀ b : Bits, %s → Rv (gW3 %s %s b) = %s := by decide +kernel'
                   % (name, i, ' ∧ '.join(conds) if conds else 'True', o(j1), o(j2), res))
    return '\n'.join(out)


print(lean_facts())
