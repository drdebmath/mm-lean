"""Exhaustive grid version of extremal_check.py: all mirror-symmetric odd-n starts whose
half-positions lie on the grid {k/(2N)} (n = 3, 5, 7)."""
import itertools
from fractions import Fraction as F
from extremal_check import costs

for n, N in [(3, 200), (5, 60), (7, 24), (9, 14)]:
    h = (n - 1) // 2
    bad = tot = 0
    ex = None
    for a in itertools.combinations(range(1, N), h):
        a = [F(t, 2 * N) for t in a]
        x = [F(0)] + a + [1 - t for t in reversed(a)]
        tot += 1
        for mode in ('lifted', 'shortest'):
            c = costs(x, mode)
            if c[0] != min(c):
                bad += 1
                ex = ex or (mode, [str(t) for t in x])
    print(f'n={n}: {tot} starts, axis robot not extremal in {bad} (mode,start) pairs', ex or '')
