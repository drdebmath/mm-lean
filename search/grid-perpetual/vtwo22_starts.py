"""The paper's rules (vtwo22.py, pictures matched in every rotation): on the 3x3 grid, every start
of two robots at distance at most two (colours L/F, F/F, L/L) misses a node; on the other grids
2..N some start works."""
import sys, itertools
from vtwo22 import run, OFFS
N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
for m in range(2, N + 1):
    for n in range(2, N + 1):
        good = total = 0
        for p in itertools.product(range(m), range(n)):
            for off in OFFS:
                q = (p[0] + off[0], p[1] + off[1])
                if not (0 <= q[0] < m and 0 <= q[1] < n): continue
                for cols in [('L', 'F'), ('F', 'F'), ('L', 'L')]:
                    total += 1
                    try:
                        r = run(m, n, ((p, cols[0]), (q, cols[1])))
                    except ValueError:
                        continue
                    good += r[0] == 'ok'
        print(m, n, 'starts that explore:', good, 'of', total)
