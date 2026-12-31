"""Table v3: two robots, two colours, ONE start for every grid.
The start is the constant configuration  <(0,0), colour 0 ; (0,1), colour 1>.

Usage: python v3.py MAX        every grid with sides 2..MAX (2 x 2 excluded), the fixed start
       python v3.py m n        trace of one grid
View and action codes: see tsim.py (wt, rel, own, other -> colour, move)."""
import sys
from tsim import run, view, parse, show

TABLE = (
    # open node
    "0,0,0,0,0,0;"                                  # alone, colour 0: stay
    "0,2,0,0,0,2;0,2,0,1,0,2;0,2,1,0,1,4;"          # other robot on the neighbour p
    # side node
    "1,0,0,0,0,1;1,0,1,0,1,3;"                      # alone: walk (0 clockwise, 1 counterclockwise)
    "1,1,0,1,0,2;1,1,1,0,1,1;"                      # tower
    "1,2,0,0,0,1;1,2,1,0,1,1;"                      # other robot below
    "1,3,0,0,0,0;1,3,0,1,0,1;1,3,1,0,1,1;1,3,1,1,1,2;"   # other robot on the left
    "1,4,0,1,1,1;1,4,1,0,1,3;1,4,1,1,0,2;"          # other robot on the right
    # corner
    "2,0,0,0,1,2;2,0,1,0,0,1;"                      # alone: turn back, change colour
    "2,1,0,1,0,0;2,1,1,0,1,0;"                      # tower: stay
    "2,2,0,0,0,0;2,2,0,1,1,1;2,2,1,0,1,0;"          # other robot on the clockwise neighbour
    "2,3,1,0,0,1;2,3,1,1,1,1"                       # other robot on the counterclockwise neighbour
)
T = parse(TABLE)
START = (0, 0, 0, 0, 1, 1)


if __name__ == '__main__':
    if len(sys.argv) == 2:
        N = int(sys.argv[1]); bad = []; used = set(); worst = 0
        for m in range(2, N + 1):
            for n in range(2, N + 1):
                if m == 2 and n == 2: continue
                st, t, x, vis = run(m, n, START, T, used=used)
                if st != 'ok': bad.append((m, n, st))
                worst = max(worst, t / (m * n))
        print('failures:', bad, '; views used', len(used), 'of', len(T), '; unused', sorted(set(T) - used),
              '; used outside the table', sorted(used - set(T)), '; max rounds/(mn) %.2f' % worst)
    else:
        m, n = int(sys.argv[1]), int(sys.argv[2])
        tr = []
        st, t, x, vis = run(m, n, START, T, trace=tr)
        for k, y in enumerate(tr):
            print(k, y[:3], y[3:], view(m, n, y, 0)[0], view(m, n, y, 1)[0])
        print(st, t, 'missing', sorted(set((r, c) for r in range(m) for c in range(n)) - vis))
