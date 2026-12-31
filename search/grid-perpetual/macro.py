"""Checks the decomposition of the orbit of V^two_22 into lanes, turns and corners
(columns as lanes, height m)."""
import sys
from vtwo22 import *

def st(L, F, cl='L', cf='F'):
    return frozenset([(L, cl), (F, cf)])

def it(m, n, s, k):
    conf = tuple(sorted(s))
    for _ in range(k):
        conf = step(m, n, conf)
    return frozenset(conf)

def check(m, n):
    errs = []
    def go(s, k, t, name):
        r = it(m, n, s, k)
        if r != t:
            errs.append((name, sorted(s), k, sorted(r), sorted(t)))
        return t
    SU2 = lambda c: st((m-3, c), (m-1, c))
    SD1 = lambda c: st((1, c), (0, c))
    SD2 = lambda c: st((2, c), (0, c))
    SU1 = lambda c: st((m-2, c), (m-1, c))
    s = SU2(1); c = 1
    # east half
    while True:
        if c % 2 == 1:
            if c == n - 1:
                s = go(s, m - 4, st((1, c), (3, c)), 'U2last')
                s = go(s, 2, SD2(c - 1), 'C21TR'); break
            s = go(s, m - 3, st((0, c), (2, c)), 'U2')
            s = go(s, 3, SD1(c + 1), 'RT')
        else:
            if c == n - 1:
                s = go(s, m - 3, st((m-2, c), (m-3, c)), 'D1last')
                s = go(s, 2, SU1(c - 1), 'C19BR'); break
            s = go(s, m - 2, st((m-1, c), (m-2, c)), 'D1')
            s = go(s, 3, SU2(c + 1), 'LB')
        c += 1
    c -= 1
    # west half
    down = (s == SD2(c))
    while True:
        if down:
            if c == 0:
                s = go(s, m - 4, st((m-2, 0), (m-4, 0)), 'D2last')
                s = go(s, 2, SU2(1), 'C21BL'); break
            s = go(s, m - 3, st((m-1, c), (m-3, c)), 'D2')
            s = go(s, 3, SU1(c - 1), 'RB')
        else:
            s = go(s, m - 2, st((0, c), (1, c)), 'U1')
            s = go(s, 3, SD2(c - 1), 'LT')
        c -= 1; down = not down
    return errs

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    for m in range(4, N + 1):
        for n in range(2, N + 1):
            try:
                e = check(m, n)
            except Exception as ex:
                e = [('exc', str(ex)[:100])]
            if e:
                print(m, n, e[:2])
    print('done')
