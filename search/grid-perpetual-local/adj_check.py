"""Which placements of the adjacent pattern (0 on (r,c), 1 on (r,c+1)) explore, for a table."""
import sys
from sim import NEW_EXCL, Grid
sys.path.insert(0, '../grid-perpetual')
OLD = {
    (0, 2, 0, 0): (1, 2), (0, 2, 0, 1): (0, 2), (0, 2, 1, 0): (1, 4),
    (1, 0, 0, 0): (0, 1), (1, 0, 1, 0): (1, 3),
    (1, 2, 0, 0): (0, 2), (1, 2, 1, 0): (0, 1),
    (1, 3, 0, 1): (0, 1), (1, 3, 1, 0): (0, 2),
    (1, 4, 0, 1): (0, 1), (1, 4, 1, 0): (1, 3),
    (2, 0, 0, 0): (1, 2), (2, 0, 1, 0): (0, 1),
}
for name, T in (('OLD', OLD), ('NEW_EXCL', NEW_EXCL)):
    for (m, n) in ((8, 8), (10, 10), (11, 11), (10, 12), (6, 9)):
        G = Grid(m, n, T)
        pic = [['.'] * (n - 1) for _ in range(m)]
        for r in range(m):
            for c in range(n - 1):
                o = G.outcome((r, c, 0, r, c + 1, 1))
                pic[r][c] = {'ok': '+', 'excl': 'x', 'nocover': '-'}[o]
        print(name, m, n); print('\n'.join(''.join(row) for row in pic))
