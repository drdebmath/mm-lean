"""Independent check (Python simulator sim.py, not the C search) of a table found by local_search.c:
on every m x n grid with lo <= m, n <= hi, from EVERY placement of the local pattern
P = {colour 0 on (r,c), colour 1 on (r,c+1)} and of each of its four rotations, the run reaches a
cycle that covers every node, with no tower and no edge swap on the way (exclusive), meeting only
views of the table; under R1 the run is deterministic (the table never moves at a symmetric view)."""
import sys, time
from sim import Grid


def load(f):
    T = {}
    for e in open(f).read().strip().strip(';').split(';'):
        a = tuple(map(int, e.split(','))); T[a[:4]] = a[4:]
    return T


def rot(off, k):
    dr, dc = off
    for _ in range(k): dr, dc = dc, -dr
    return (dr, dc)


if __name__ == '__main__':
    T = load(sys.argv[1]); lo, hi = int(sys.argv[2]), int(sys.argv[3])
    assert all(T[k][1] == 0 for k in T if k[0] == 0 and k[1] in (0, 1)), 'moves at a symmetric view'
    t0 = time.time(); bad = []; nplac = 0
    for m in range(lo, hi + 1):
        for n in range(lo, hi + 1):
            G = Grid(m, n, T)
            for k in range(4):
                dr, dc = rot((0, 1), k)
                for r in range(m):
                    for c in range(n):
                        if 0 <= r + dr < m and 0 <= c + dc < n:
                            nplac += 1
                            o = G.outcome((r, c, 0, r + dr, c + dc, 1))
                            if o != 'ok': bad.append((m, n, k, r, c, o))
            if G.undef: bad.append((m, n, 'undefined views', sorted(G.undef)))
    print(sys.argv[1], 'grids %d..%d, placements checked %d, failures %d' % (lo, hi, nplac, len(bad)), bad[:10])
    print('time %.1fs' % (time.time() - t0))
