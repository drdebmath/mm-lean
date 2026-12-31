"""Part 1 (a): does NEW_EXCL explore from EVERY placement (translation) of its start pattern,
and of each rotation of the pattern?  Patterns: the designated starts of theorem3_thin_report.md,
written as (colour at offset 0, offset (dr, dc), colour there)."""
import sys, time
from sim import NEW_EXCL, Grid

PATTERNS = {
    'big (1@(0,0), 0@(0,3))': (1, (0, 3), 0),
    'thin3 (0@(0,0), 0@(1,1))': (0, (1, 1), 0),
    'thin2 (0@(0,0), 0@(1,0))': (0, (1, 0), 0),
}


def rot(off, k):
    dr, dc = off
    for _ in range(k): dr, dc = dc, -dr
    return (dr, dc)


def check(m, n, pat, k, G):
    c0, off, c1 = pat
    dr, dc = rot(off, k)
    total = 0; good = 0; fails = {}
    for r in range(m):
        for c in range(n):
            r2, c2 = r + dr, c + dc
            if not (0 <= r2 < m and 0 <= c2 < n): continue
            total += 1
            o = G.outcome((r, c, c0, r2, c2, c1))
            if o == 'ok': good += 1
            else: fails.setdefault(o, []).append((r, c))
    return total, good, fails


if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    for name, pat in PATTERNS.items():
        for k in range(4):
            line = []
            allok = True
            for m in range(lo, hi + 1):
                for n in range(lo, hi + 1):
                    G = Grid(m, n, NEW_EXCL)
                    tot, good, fails = check(m, n, pat, k, G)
                    if tot and good < tot: allok = False
                    line.append('%dx%d:%d/%d' % (m, n, good, tot))
            print(name, 'rotation', k, 'every placement explores on every grid:', allok)
            print('   ', ' '.join(line))
    print('time %.1fs' % (time.time() - t0))
