# Equilateral starts of Nakai et al.'s Algorithm 4 (nakai_replay.py), with exact arithmetic in
# Q(sqrt 3): numbers a + b*sqrt3, a, b rational; signs decided exactly.  Random schedulers
# (nakai_replay.SCHED) and the bounded exhaustive search of nakai_dfs.py.
# Usage: python3 nakai_q3.py runs depth
import sys, random
from fractions import Fraction as Fr
from collections import Counter

class Q3:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0):
        if isinstance(a, Q3): s.a, s.b = a.a, a.b; return
        s.a = Fr(a); s.b = Fr(b)
    @staticmethod
    def c(x): return x if isinstance(x, Q3) else Q3(x)
    def __add__(s, o): o = Q3.c(o); return Q3(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Q3(-s.a, -s.b)
    def __sub__(s, o): o = Q3.c(o); return Q3(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return Q3.c(o) - s
    def __mul__(s, o): o = Q3.c(o); return Q3(s.a*o.a + 3*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = Q3.c(o); den = o.a*o.a - 3*o.b*o.b
        return s * Q3(o.a/den, -o.b/den)
    def __rtruediv__(s, o): return Q3.c(o) / s
    def sign(s):
        a, b = s.a, s.b
        if a >= 0 and b >= 0: return 0 if (a == 0 and b == 0) else 1
        if a <= 0 and b <= 0: return -1
        return (1 if a > 0 else -1) if a*a > 3*b*b else (1 if b > 0 else -1)
    def __eq__(s, o): o = Q3.c(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __lt__(s, o): return (s - o).sign() < 0
    def __le__(s, o): return (s - o).sign() <= 0
    def __gt__(s, o): return (s - o).sign() > 0
    def __ge__(s, o): return (s - o).sign() >= 0
    def __repr__(s): return f'{s.a}+{s.b}r3' if s.b else f'{s.a}'
    __str__ = __repr__

import nakai_replay as N
import nakai_dfs as D
r3 = Q3(0, 1)
def P(x, y): return (Q3(x), Q3(y))

STARTS = {
    3: [[P(0, 0), P(2, 0), (Q3(1), r3)],                       # equilateral
        [P(0, 0), P(8, 0), (Q3(4), 4*r3)]],                    # larger (several delta-steps)
    4: [[P(0, 0), P(2, 0), (Q3(1), r3), (Q3(1), r3/3)],        # equilateral + centre
        [P(0, 0), P(0, 0), P(4, 0), (Q3(2), 2*r3)],            # equilateral, a tower at a vertex
        [P(0, 0), P(4, 0), (Q3(2), 2*r3), (Q3(2), r3)]],       # equilateral + interior point
}

def randomized(n, R, seed):
    rng = random.Random(seed); res = Counter(); bad = []
    for st in STARTS[n]:
        for name, sc in N.SCHED.items():
            for rep in range(R):
                r, s, tr = N.run(st, rng, bias=sc)
                res[(name, r)] += 1
                if r != 'gathered' and len(bad) < 3: bad.append((st, r, s.pos, s.col, tr[-30:]))
    print('n', n, dict(res), 'undefined', dict(N.UNDEF))
    for b in bad: print(b)

if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    for n in (3, 4): randomized(n, R, n)
    for st in STARTS[3]:
        f, cnt = D.search(st, depth)
        print('dfs', [tuple(map(str, p)) for p in st], 'states', cnt, 'STUCK' if f else 'ok')
        for x in f: print('  ', x[2])
