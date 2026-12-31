"""For a table, list on each grid every start (two robots anywhere, any colours) that explores and stops."""
import sys, itertools
from tsim import run
def good_starts(T, m, n):
    out = []
    cells = [(r, c) for r in range(m) for c in range(n)]
    for a in cells:
        for b in cells:
            for ca in (0, 1):
                for cb in (0, 1):
                    st, t, x, vis = run(m, n, (a[0], a[1], ca, b[0], b[1], cb), T)
                    if st == 'ok': out.append(((a[0], a[1], ca, b[0], b[1], cb), t))
    return out
if __name__ == '__main__':
    import v1
    for (m, n) in [(2,3),(3,2),(3,3),(2,4),(4,2),(2,5),(5,2),(2,6),(6,2),(2,7),(7,2),(3,4),(4,3),(3,5),(5,3)]:
        g = good_starts(v1.T, m, n)
        print(m, n, len(g), g[:6])
