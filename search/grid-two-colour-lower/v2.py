"""Table v2 = v1 on the 25 views it uses, completed by term_search (FIX = v1_fix.txt,
GRIDS = 3,3;2,3;...;2,12) on the 12 other views that two robots can have next to a wall.
Usage: python v2.py MAX        every grid with sides 2..MAX (2 x 2 excluded), designated start
       python v2.py m n        trace"""
import sys
from tsim import run, view, parse, show

TABLE = ("0,0,1,0,1,0;0,2,0,0,0,2;0,2,0,1,0,2;0,2,1,0,1,4;0,2,1,1,1,3;1,0,0,0,0,1;1,0,1,0,1,3;"
         "1,1,0,0,1,0;1,1,0,1,1,0;1,1,1,0,1,1;1,1,1,1,1,1;1,2,0,0,0,1;1,2,0,1,0,3;1,2,1,0,0,1;"
         "1,2,1,1,0,2;1,3,0,0,0,0;1,3,0,1,0,1;1,3,1,0,1,1;1,3,1,1,1,2;1,4,0,0,1,3;1,4,0,1,1,1;"
         "1,4,1,0,1,3;1,4,1,1,0,2;2,0,0,0,1,2;2,0,1,0,0,1;2,1,0,0,0,1;2,1,0,1,0,0;2,1,1,0,0,2;"
         "2,1,1,1,1,0;2,2,0,0,0,0;2,2,0,1,1,1;2,2,1,0,0,1;2,2,1,1,0,0;2,3,0,0,0,1;2,3,0,1,0,0;"
         "2,3,1,0,0,1;2,3,1,1,1,1")
T = parse(TABLE)


def rot(m, n, x):
    """the configuration x of the m x n grid, turned a quarter clockwise: a configuration of the
    n x m grid ((r, c) -> (c, m - 1 - r))"""
    return (x[1], m - 1 - x[0], x[2], x[4], m - 1 - x[3], x[5])


def start_wide(m, n):
    """m rows, n columns, n >= m or as stated"""
    if m == 3 and n == 3: return (0, 0, 0, 0, 0, 1)
    if m == 2 and n == 3: return (0, 0, 0, 0, 1, 1)
    if m == 2: return (0, 0, 1, 0, 1, 1)
    if n % 2 == 0: return (1, 0, 0, 1, 1, 1)
    return (1, 0, 1, m - 2, 1, 1)


def start(m, n):
    if n == 2 or (n == 3 and m >= 4):       # turn the grid: use the start of the n x m grid
        return rot(n, m, start_wide(n, m))
    return start_wide(m, n)


if __name__ == '__main__':
    if len(sys.argv) == 2:
        N = int(sys.argv[1]); bad = []; used = set(); worst = 0
        for m in range(2, N + 1):
            for n in range(2, N + 1):
                if m == 2 and n == 2: continue
                st, t, x, vis = run(m, n, start(m, n), T, used=used)
                if st != 'ok': bad.append((m, n, st))
                worst = max(worst, t / (m * n))
        print('failures:', bad, '; views used', len(used), 'of', len(T), '; unused', sorted(set(T) - used),
              '; used outside the table', sorted(used - set(T)), '; max rounds/(mn) %.2f' % worst)
    else:
        m, n = int(sys.argv[1]), int(sys.argv[2])
        tr = []
        st, t, x, vis = run(m, n, start(m, n), T, trace=tr)
        for k, y in enumerate(tr):
            print(k, y[:3], y[3:], view(m, n, y, 0)[0], view(m, n, y, 1)[0])
        print(st, t, 'missing', sorted(set((r, c) for r in range(m) for c in range(n)) - vis))
