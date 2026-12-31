"""Which constant starts in the block (0,0),(0,1),(1,0),(1,1) work with the table v3 on every
grid with sides 2..N (2 x 2 excluded)?  And: the start S* turned into the other three corners.
Usage: python allstarts.py N"""
import sys
from tsim import run
from v3 import T

N = int(sys.argv[1]) if len(sys.argv) > 1 else 14
grids = [(m, n) for m in range(2, N + 1) for n in range(2, N + 1) if (m, n) != (2, 2)]
block = [(0, 0), (0, 1), (1, 0), (1, 1)]
good = []
for i, a in enumerate(block):
    for b in block[i:]:
        for ca in (0, 1):
            for cb in (0, 1):
                if a == b and ca > cb: continue
                x = a + (ca,) + b + (cb,)
                fails = [g for g in grids if run(g[0], g[1], x, T)[0] != 'ok']
                if not fails: good.append(x)
                elif len(fails) < len(grids) // 2:
                    print('start', x, 'fails on', len(fails), 'of', len(grids), 'grids, e.g.', fails[:6])
print('constant starts in the block that work on every grid with sides 2..%d:' % N, good)
# S* in the four corners: corner robot 0, robot 1 on the clockwise neighbour of the corner
bad = []
for (m, n) in grids:
    for x in ((0, n - 1, 0, 1, n - 1, 1), (m - 1, n - 1, 0, m - 1, n - 2, 1), (m - 1, 0, 0, m - 2, 0, 1)):
        if run(m, n, x, T)[0] != 'ok': bad.append((m, n, x))
print('S* turned into the other three corners: failures', bad)
