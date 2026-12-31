"""Checks, statement by statement, Section 4 of proof/grid-two-colour-fixed-start.md against the
simulator, on every grid with sides up to N (default 16), and the run from the fixed start on
every grid with sides up to M (default 2 N).
A state is the unordered pair of (row, column, colour); `nxt` is one round of the table v3."""
import sys
from tsim import step
from v3 import T, START

N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
M = int(sys.argv[2]) if len(sys.argv) > 2 else 2 * N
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


def halt(m, n, s, vis):
    """runs until the state does not change; returns (final state, rounds)"""
    k = 0
    while True:
        vis.update((b[0], b[1]) for b in s)
        t = nxt(m, n, s)
        if t == s: return s, k
        s = t; k += 1
        assert k < 20 * (m + n) * (m + n) + 100, 'no stop'


def eq(a, b, what):
    global nchecks
    nchecks += 1
    assert a == b, (what, a, b)


def ok(c, what):
    global nchecks
    nchecks += 1
    assert c, what


def D(r, x): return S((r, x, 0), (r, x + 1, 1))
def U(r, x): return S((r, x, 1), (r, x + 1, 0))
def R(r): return S((r, 0, 0), (r, 1, 0))
def W(m, j): return S((m - 1, j, 0), (m - 1, j + 2, 0))
def TW(m): return S((m - 1, 1, 1), (m - 1, 1, 0))
def psi(m, n, s): return S(*[(m - 1 - b[0], n - 1 - b[1], b[2]) for b in s])       # half turn
def psiV(m, n, V): return set((m - 1 - r, n - 1 - c) for (r, c) in V)
def rot(A, B, s): return S(*[(b[1], A - 1 - b[0], b[2]) for b in s])               # A x B -> B x A, clockwise
def rotV(A, B, V): return set((c, A - 1 - r) for (r, c) in V)
def row(n, r): return set((r, c) for c in range(n))
def col(m, c, lo=0, hi=None): return set((r, c) for r in range(lo, m if hi is None else hi + 1))
def allnodes(m, n): return set((r, c) for r in range(m) for c in range(n))


S_STAR = S((0, 0, 0), (0, 1, 1))
assert S(START[:3], START[3:]) == S_STAR
S0 = S((0, 1, 1), (0, 2, 1))


def pN(x, k): return (x - k, 1) if k <= x else (k - x, 0)
def qN(n, x, k): return (x + 1 + k, 0) if x + 1 + k <= n - 1 else (2 * n - 3 - x - k, 1)
def wN(n, x, k):
    p, q = pN(x, k), qN(n, x, k)
    return S((0, p[0], p[1]), (0, q[0], q[1]))


def epilogue_cover(m, n):
    """what the run from Q 1 = D(1, n-2) occupies (m >= 3, n >= 3)"""
    return (col(m, n - 2, 1) | col(m, n - 1, 1) | row(n, m - 1) | col(m, 0) | col(m, 1, 0, m - 2))


def main_cover(m, n, x):
    V = set((r, c) for r in range(1, m) for c in range(x, n - 1))
    V |= row(n, m - 1) | col(m, 0, 1) | col(m, n - 1, 1)
    if x <= n - 3: V |= row(n, 0)
    return V


# ---------------------------------------------------------------- the two walls, any m >= 2
for m in range(2, N + 1):
    for n in range(3, N + 1):
        eq(nxt(m, n, S_STAR), S0, 'S1')
        for z in range(1, n - 1):
            eq(nxt(m, n, S((0, z, 1), (0, z + 1, 1))), D(1, z), 'N4')
        for x in range(1, n - 2):                       # 1 <= x <= n - 3
            eq(nxt(m, n, U(0, x)), wN(n, x, 1), 'N1')
            for k in range(1, n - 2):                   # 1 <= k <= n - 3
                eq(nxt(m, n, wN(n, x, k)), wN(n, x, k + 1), 'N2')
                ok(qN(n, x, k)[0] - pN(x, k)[0] >= 3, 'N2 distance')
            y = n - 2 - x
            eq(wN(n, x, n - 2), S((0, y, 0), (0, y + 1, 1)), 'N2 end')
            eq(nxt(m, n, S((0, y, 0), (0, y + 1, 1))), S((0, y + 1, 1), (0, y + 2, 1)), 'N3')
            vis = set()
            eq(it(m, n, U(0, x), n, vis), D(1, n - 1 - x), 'Lemma North')
            ok(row(n, 0) <= vis, 'Lemma North cover')
            vis = set()
            eq(it(m, n, D(m - 1, x), n, vis), U(m - 2, n - 3 - x), 'Lemma South')
            ok(row(n, m - 1) <= vis, 'Lemma South cover')
            eq(psi(m, n, D(m - 1, x)), U(0, n - 2 - x), 'psi 1')
            eq(psi(m, n, D(1, x + 1)), U(m - 2, n - 3 - x), 'psi 2')
        # the walkers on the last wall but one (E1)-(E5): any m >= 2
        eq(nxt(m, n, D(m - 1, n - 2)), S((m - 1, n - 3, 0), (m - 1, n - 1, 1)), 'E1')
        if n >= 4:
            eq(nxt(m, n, S((m - 1, n - 3, 0), (m - 1, n - 1, 1))), W(m, n - 4), 'E2')
            for j in range(1, n - 3):
                eq(nxt(m, n, W(m, j)), W(m, j - 1), 'E3')
            eq(nxt(m, n, W(m, 0)), TW(m), 'E4')
        else:
            eq(nxt(m, n, S((m - 1, 0, 0), (m - 1, 2, 1))), TW(m), 'E2 (n = 3)')
        eq(it(m, n, D(m - 1, n - 2), n - 1), TW(m), 'E1-E4')
        eq(nxt(m, n, TW(m)), S((m - 1, 0, 1), (m - 2, 1, 0)), 'E5')

# ---------------------------------------------------------------- wide grids: m >= 3, n >= 3
for m in range(3, N + 1):
    for n in range(3, N + 1):
        for r in range(1, m - 1):
            for x in range(1, n - 2):
                eq(nxt(m, n, D(r, x)), D(r + 1, x), 'P1')
                eq(nxt(m, n, U(r, x)), U(r - 1, x), 'P2')
            eq(nxt(m, n, D(r, n - 2)), D(r + 1, n - 2), 'Q')
            eq(nxt(m, n, R(r)), R(r - 1), 'E7')
        eq(nxt(m, n, S((m - 1, 0, 1), (m - 2, 1, 0))), R(m - 2), 'E6')
        eq(nxt(m, n, R(0)), R(0), 'E8')
        vis = set()
        f, k = halt(m, n, D(1, n - 2), vis)
        eq(f, R(0), 'Lemma Last: final state'); eq(k, 2 * m + n - 3, 'Lemma Last: rounds')
        ok(epilogue_cover(m, n) <= vis, 'Lemma Last: cover')
        eq(psi(m, n, D(1, n - 2)), U(m - 2, 0), 'psi 3')
        vis = set()
        f, k = halt(m, n, U(m - 2, 0), vis)
        eq(f, psi(m, n, R(0)), 'Lemma Last (half turn): final state')
        ok(psiV(m, n, epilogue_cover(m, n)) <= vis, 'Lemma Last (half turn): cover')
        for x in range(1, n - 1):                       # 1 <= x <= n - 2
            vis = set()
            f, k = halt(m, n, D(1, x), vis)
            eq(f, R(0) if (n - x) % 2 == 0 else psi(m, n, R(0)), 'Lemma Main: final state')
            ok(main_cover(m, n, x) <= vis, 'Lemma Main: cover')
            if x <= n - 4:
                eq(it(m, n, D(1, x), 2 * (m + n - 2)), D(1, x + 2), 'cycle')

# ---------------------------------------------------------------- two rows: m = 2, n >= 3
for n in range(3, 3 * N):
    def X(t): return (1, 0, 1) if t % 2 == 0 else (0, 0, 0)
    def Y(t): return (0, 1 + t, 0) if t <= n - 2 else (0, 2 * n - 3 - t, 1)
    def K(t): return S(X(t), Y(t))
    eq(nxt(2, n, TW(2)), K(0), 'T5')
    for t in range(0, 2 * n - 4):
        eq(nxt(2, n, K(t)), K(t + 1), 'T6')
    eq(K(2 * n - 4), S((1, 0, 1), (0, 1, 1)), 'T6 end')
    TN = S((0, 0, 0), (0, 0, 1))
    eq(nxt(2, n, K(2 * n - 4)), TN, 'T7')
    eq(nxt(2, n, TN), TN, 'T8')
    vis = set()
    f, k = halt(2, n, D(1, n - 2), vis)
    eq(f, TN, 'Lemma Last2: final state'); eq(k, 3 * n - 3, 'Lemma Last2: rounds')
    eq(vis, allnodes(2, n), 'Lemma Last2: cover')
    vis = set()
    f, k = halt(2, n, U(0, 0), vis)
    eq(f, psi(2, n, TN), 'Lemma Last2 (half turn)'); eq(k, 3 * n - 3, 'Lemma Last2 (half turn): rounds')
    eq(vis, allnodes(2, n), 'Lemma Last2 (half turn): cover')
    for x in range(1, n - 1):
        vis = set()
        f, k = halt(2, n, D(1, x), vis)
        eq(f, TN if (n - x) % 2 == 0 else psi(2, n, TN), 'Lemma Main2: final state')
        eq(vis, allnodes(2, n), 'Lemma Main2: cover')

# ---------------------------------------------------------------- two columns: n = 2, m >= 3
for m in range(3, 3 * N):
    s1 = S((0, 1, 1), (1, 1, 0))
    eq(nxt(m, 2, S_STAR), s1, 'K0')
    eq(rot(2, m, U(0, 0)), s1, 'K0 is the quarter turn of U 0 0')
    a = U(0, 0); b = s1                                  # the rule commutes with the quarter turn
    for _ in range(3 * m - 3):
        a = nxt(2, m, a); b = nxt(m, 2, b)
        eq(rot(2, m, a), b, 'quarter turn')
    eq(nxt(m, 2, b), b, 'two columns: final state')
    eq(b, S((m - 1, 0, 0), (m - 1, 0, 1)), 'two columns: the tower in the south-west corner')

# ---------------------------------------------------------------- the theorem, sides 2..M
total = 0
for m in range(2, M + 1):
    for n in range(2, M + 1):
        if m == 2 and n == 2: continue
        vis = set()
        f, k = halt(m, n, S_STAR, vis)
        eq(vis, allnodes(m, n), 'Theorem: every node occupied')
        if n == 2: eq(k, 3 * m - 2, 'rounds, two columns')
        elif m == 2: pass
        else:
            eq(f, R(0) if n % 2 == 1 else psi(m, n, R(0)), 'Theorem: final state')
            c = (n - 3) // 2                             # number of cycles D(1,x) -> D(1,x+2)
            last = 2 * m + n - 3
            if n % 2 == 0: last += (m - 2) + n
            eq(k, 2 + 2 * (m + n - 2) * c + last, 'Theorem: rounds')
        total += k
print('all checks passed: %d checks; sides up to %d for the statements, up to %d for the theorem (%d rounds)'
      % (nchecks, N, M, total))
