from sim import step
from validate_local import load
T = load('found_6_10.txt')
def same(x, y): return x == y or x == y[3:] + y[:3]
def SR(R, C, c): return (1, c, 0, 1, c + 1, 1)
def NR(R, C, c): return (R - 2, c, 1, R - 2, c + 1, 0)
def sigS(A, B, x): return (B - 1 - x[1], x[0], x[2], B - 1 - x[4], x[3], x[5])  # A x B -> B x A
def siginvS(A, B, y): return (y[1], B - 1 - y[0], y[2], y[4], B - 1 - y[3], y[5])  # B x A -> A x B
def psiS(A, B, x): return (A - 1 - x[0], B - 1 - x[1], x[2], A - 1 - x[3], B - 1 - x[4], x[5])
def reach(R, C, x, y, maxt):
    for t in range(maxt + 1):
        if same(x, y): return t
        x2 = step(R, C, x, T)
        if x2[:2] == x2[3:5]: return 'tower'
        x = x2
    return None
res = {}
for C in range(5, 30):
    # S4: on A x 4 grid: NR(0) -> SR(1)
    A = C
    res.setdefault('S4 NR_{A,4}(0)->SR_{A,4}(1) minus A', set()).add(reach(A, 4, NR(A, 4, 0), SR(A, 4, 1), 10 * A) - A)
    # S3a: X(3,C) -> siginv(NR_{C,3}(0))
    res.setdefault('S3a X(3,C)->sig^-1 NR_{C,3}(0) minus C', set()).add(reach(3, C, SR(3, C, C - 3), siginvS(3, C, NR(C, 3, 0)), 10 * C) - C)
    # S3b: on A x 3 grid: NR(0) -> sigS(3,A, NR_{3,A}(A-4))
    res.setdefault('S3b NR_{A,3}(0)->sig NR_{3,A}(A-4) minus A', set()).add(reach(A, 3, NR(A, 3, 0), sigS(3, A, NR(3, A, A - 4)), 10 * A) - A)
for k, v in res.items(): print(k, v)
