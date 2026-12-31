"""Compact macro summary: list the pair segments (robots adjacent) of the cycle, as
(start time, length, config at start)."""
import sys
from sim import NEW_EXCL, step, canon
from validate_local import load
def summary(T, m, n, x):
    def adj(x): return abs(x[0]-x[3]) + abs(x[1]-x[4]) <= 1
    seen = {}; hist = []; t = 0
    while canon(x) not in seen:
        seen[canon(x)] = t; hist.append(x); x = step(m, n, x, T); t += 1
    t0 = seen[canon(x)]
    segs = []; prev = None
    for i, z in enumerate(hist):
        a = adj(z)
        if a and not prev: segs.append([i, 0, z])
        if a: segs[-1][1] += 1
        prev = a
    return t0, t - t0, segs
if __name__ == '__main__':
    T = NEW_EXCL if sys.argv[1] == 'excl' else load(sys.argv[1])
    x = tuple(map(int, sys.argv[2].split(',')))
    for g in sys.argv[3:]:
        m, n = map(int, g.split('x'))
        t0, P, segs = summary(T, m, n, x)
        print('== %dx%d pre %d period %d, %d pair segments' % (m, n, t0, P, len(segs)))
        print('  ', ' '.join('%d+%d' % (s[0], s[1]) for s in segs))
