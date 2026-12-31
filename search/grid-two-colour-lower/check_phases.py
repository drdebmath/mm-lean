"""Checks, lemma by lemma, the statements of proof/grid-two-colour-chirality-lower.md, Section 3,
against the simulator, on every grid with sides up to N (default 16).
A state is the unordered pair of (row, column, colour); `nxt` is one round of the table v2."""
import sys
from tsim import step
from v2 import T

N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
nchecks = 0


def S(*bots):
    return tuple(sorted(bots))


def nxt(m, n, s):
    (a, b) = s
    y = step(m, n, (a[0], a[1], a[2], b[0], b[1], b[2]), T)
    return S(y[:3], y[3:])


def it(m, n, s, k, vis=None):
    for _ in range(k):
        if vis is not None: vis.update((b[0], b[1]) for b in s)
        s = nxt(m, n, s)
    if vis is not None: vis.update((b[0], b[1]) for b in s)
    return s


def eq(a, b, what):
    global nchecks
    nchecks += 1
    assert a == b, (what, a, b)


def D(r, x): return S((r, x, 0), (r, x + 1, 1))
def U(r, x): return S((r, x, 1), (r, x + 1, 0))
def E0(m, n, r): return S((r, n - 2, 0), (r, n - 1, 0))


def sig(A, B, s):   # the quarter turn of MobilityMatters (GridPerpetualVTwo22.sig): A x B -> B x A
    return S(*[(B - 1 - b[1], b[0], b[2]) for b in s])


def SA(m, n): return S((1, 0, 0), (1, 1, 1))
def SB(m, n): return S((1, 0, 1), (m - 2, 1, 1))
def SC(n): return S((0, 0, 1), (0, 1, 1))
T33 = S((0, 0, 0), (0, 0, 1))


def wide(m, n): return SA(m, n) if n % 2 == 0 else SB(m, n)


def s0(m, n):
    if m == 3 and n == 3: return T33
    if m == 2: return SC(n)
    if n == 2: return sig(2, m, SC(m))
    if n == 3: return sig(3, m, wide(3, m))
    return wide(m, n)


def halts(m, n, s, need=None):
    """the run from s reaches a fixed point; returns (rounds, fixed point, visited)"""
    vis = set(); t = 0
    while True:
        vis.update((b[0], b[1]) for b in s)
        y = nxt(m, n, s)
        if y == s: return t, s, vis
        s = y; t += 1
        assert t < 50 * (m + n) ** 2 + 100, ('no halt', m, n)


for m in range(3, N + 1):
    for n in range(4, N + 1):
        # L1 / N1: the pair in the open
        for x in range(1, n - 2):
            for r in range(1, m - 1):
                eq(nxt(m, n, D(r, x)), D(r + 1, x), 'L1')
                eq(nxt(m, n, U(r, x)), U(r - 1, x), 'N1')
        # the north wall: N2, the walkers, N4, N5
        for x in range(1, n - 2):
            s = nxt(m, n, U(0, x)); eq(s, S((0, x - 1, 1), (0, x + 2, 0)), 'N2')
            for k in range(1, n - 1):
                P = (0, x - k, 1) if k <= x else (0, k - x, 0)
                Q = (0, x + 1 + k, 0) if k <= n - 2 - x else (0, 2 * n - 3 - x - k, 1)
                eq(s, S(P, Q), 'N3')
                if k < n - 2:
                    assert Q[1] - P[1] >= 3
                    s = nxt(m, n, s)
            y = n - 2 - x
            eq(s, S((0, y, 0), (0, y + 1, 1)), 'N3 end')
            s = nxt(m, n, s); eq(s, S((0, y + 1, 1), (0, y + 2, 1)), 'N4')
            s = nxt(m, n, s); eq(s, D(1, n - 1 - x), 'N5')
            vis = set(); eq(it(m, n, U(0, x), n, vis), D(1, n - 1 - x), 'North')
            assert all((0, c) in vis for c in range(n))
        # the south wall
        for x in range(1, n - 3):
            vis = set(); eq(it(m, n, D(m - 1, x), n, vis), U(m - 2, n - 3 - x), 'South')
            assert all((m - 1, c) in vis for c in range(n))
        for z in range(1, n - 2):
            eq(nxt(m, n, S((m - 1, z, 1), (m - 1, z + 1, 1))), U(m - 2, z), 'L5')
        # the last descent
        eq(nxt(m, n, D(1, n - 2)), E0(m, n, 2), 'F1')
        for r in range(2, m - 1):
            eq(nxt(m, n, E0(m, n, r)), E0(m, n, r + 1), 'F2')
        eq(nxt(m, n, E0(m, n, m - 1)), E0(m, n, m - 1), 'F3')
        # the cycle and the main statement
        for x in range(3, n - 2, 2):
            eq(it(m, n, U(0, x), 2 * n + 2 * (m - 2)), U(0, x - 2), 'Cycle')
        for x in range(1, n - 2, 2):
            t, f, vis = halts(m, n, U(m - 2, x))
            eq(f, E0(m, n, m - 1), 'Main end')
            assert all((0, c) in vis for c in range(n))
            assert all((r, c) in vis for r in range(m - 1) for c in range(1, x + 2))
            assert all((r, c) in vis for r in range(m) for c in (n - 2, n - 1))
        # class A
        if n % 2 == 0:
            for r in range(1, m - 1):
                eq(nxt(m, n, S((r, 0, 0), (r, 1, 1))), S((r + 1, 0, 0), (r + 1, 1, 1)), 'A1')
            s = nxt(m, n, S((m - 1, 0, 0), (m - 1, 1, 1))); eq(s, S((m - 1, 0, 0), (m - 1, 2, 1)), 'A2')
            s = nxt(m, n, s); eq(s, S((m - 1, 1, 1), (m - 1, 3, 1)), 'A3')
            for j in range(1, n - 3):
                eq(nxt(m, n, S((m - 1, j, 1), (m - 1, j + 2, 1))), S((m - 1, j + 1, 1), (m - 1, j + 3, 1)), 'A4')
            s = nxt(m, n, S((m - 1, n - 3, 1), (m - 1, n - 1, 1))); eq(s, S((m - 1, n - 2, 1), (m - 1, n - 2, 0)), 'A5')
            s = nxt(m, n, s); eq(s, S((m - 1, n - 3, 1), (m - 1, n - 2, 1)), 'A6')
            vis = set()
            eq(it(m, n, SA(m, n), (m - 2) + 2 + (n - 4) + 2 + 1, vis), U(m - 2, n - 3), 'A prelude')
            assert all((m - 1, c) in vis for c in range(n)) and all((r, 0) in vis for r in range(1, m))
        else:
            for r in range(1, m - 2):
                eq(nxt(m, n, S((r, 0, 1), (m - 2, 1, 1))), S((r + 1, 0, 1), (m - 2, 1, 1)), 'B1')
            eq(nxt(m, n, S((m - 2, 0, 1), (m - 2, 1, 1))), D(m - 2, 1), 'B2')
            vis = set()
            eq(it(m, n, SB(m, n), (m - 3) + 1 + 1 + n, vis), U(m - 2, n - 4), 'B prelude')
            assert all((m - 1, c) in vis for c in range(n)) and all((r, 0) in vis for r in range(1, m))

# two rows
for n in range(3, 3 * N):
    m = 2
    s = nxt(m, n, SC(n)); eq(s, S((0, 0, 0), (1, 1, 1)), 'C0')
    def osc(par): return (0, 0, 0) if par % 2 == 1 else (1, 0, 1)
    for t in range(1, n):
        eq(s, S(osc(t), (1, t, 1)), 'C1'); s = nxt(m, n, s)
    for t in range(n, 2 * n - 1):
        eq(s, S(osc(t), (1, 2 * n - 2 - t, 0)), 'C2')
        s = nxt(m, n, s)
    eq(s, S((1, 1, 0), (1, 0, 0)), 'C3'); s = nxt(m, n, s)
    eq(s, S((1, 2, 1), (0, 0, 0)), 'C4')
    for j in range(0, n - 2):
        eq(s, S((1, 2 + j, 1), osc(j + 1)), 'C5'); s = nxt(m, n, s)
    for i in range(1, n - 1):
        eq(s, S((1, n - 1 - i, 0), osc(n - 3 + i + 1)), 'C5b')
        s = nxt(m, n, s)
    eq(s, S((1, 0, 1), (0, 0, 0)), 'C6'); s = nxt(m, n, s)
    eq(s, S((0, 0, 0), (0, 0, 0)), 'C7'); s = nxt(m, n, s)
    eq(s, S((0, 1, 0), (0, 1, 0)), 'C8'); s = nxt(m, n, s)
    for c in range(1, n):
        eq(s, S((0, c, 1), (0, c, 1)), 'C10')
        s = nxt(m, n, s)
    eq(s, S((0, n - 1, 1), (0, n - 1, 1)), 'C11')
    t, f, vis = halts(m, n, SC(n)); eq(t, 5 * n - 3, 'C time')

# every grid, the designated start
worst = 0
for m in range(2, 2 * N + 1):
    for n in range(2, 2 * N + 1):
        if m == 2 and n == 2: continue
        s = s0(m, n)
        assert all(0 <= b[0] < m and 0 <= b[1] < n for b in s)
        t, f, vis = halts(m, n, s)
        assert len(vis) == m * n, ('not explored', m, n)
        worst = max(worst, t)
        nchecks += 1
print('all checks passed:', nchecks, 'checks; sides up to', N, '(lemmas),', 2 * N, '(every grid); longest run', worst, 'rounds')
