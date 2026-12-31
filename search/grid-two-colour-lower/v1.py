"""Hand design v1 of a terminating two-colour table, and its two start modes.
Usage: python v1.py MAX   -> runs every grid with 2 <= m, n <= MAX
       python v1.py m n trace"""
import sys
from tsim import run, view

T = {
    # the run in the open: the pair (0, then 1 on its right-hand side ... ) moves sideways
    (0, 2, 0, 1): (0, 2), (0, 2, 1, 0): (1, 4),
    # arrival on a wall: the two robots walk apart
    (1, 3, 0, 1): (0, 1), (1, 4, 1, 0): (1, 3),
    # a robot alone on a wall: colour 0 walks clockwise, colour 1 counterclockwise; bounce
    (1, 0, 0, 0): (0, 1), (1, 0, 1, 0): (1, 3),
    (2, 0, 0, 0): (1, 2), (2, 0, 1, 0): (0, 1),
    # meeting on the wall: both one step clockwise, both colour 1
    (1, 3, 1, 0): (1, 1), (1, 4, 0, 1): (1, 1),
    # departure: both leave the wall, the one that has the other on its right becomes 0
    (1, 3, 1, 1): (1, 2), (1, 4, 1, 1): (0, 2), (2, 3, 1, 1): (1, 1),
    # last run, along the wall on the left: the pair becomes (0, 0)
    (1, 2, 1, 0): (0, 1), (1, 2, 0, 0): (0, 1), (0, 2, 0, 0): (0, 2),
    # terminal
    (2, 2, 0, 0): (0, 0), (1, 3, 0, 0): (0, 0),
    # mode 1: first run along the wall on the right, corner, tower
    (1, 2, 0, 1): (0, 3), (2, 3, 0, 1): (0, 0), (1, 1, 1, 0): (1, 1), (1, 1, 0, 1): (1, 0),
    # mode 2: a walker of colour 1 picks up a frozen robot of colour 1
    (1, 2, 1, 1): (0, 2), (0, 2, 1, 1): (1, 3), (0, 0, 1, 0): (1, 0), (0, 0, 0, 0): (0, 0),
}


def start(m, n):
    if n % 2 == 0:
        return (1, 0, 0, 1, 1, 1)
    return (1, 0, 1, m - 2, 1, 1)


if __name__ == '__main__':
    if len(sys.argv) == 2:
        N = int(sys.argv[1]); bad = []
        for m in range(2, N + 1):
            for n in range(2, N + 1):
                used = set()
                st, t, x, vis = run(m, n, start(m, n), T, used=used)
                if st != 'ok': bad.append((m, n, st))
        print('failures:', bad)
    else:
        m, n = int(sys.argv[1]), int(sys.argv[2])
        tr = []
        st, t, x, vis = run(m, n, start(m, n), T, trace=tr, limit=int(sys.argv[3]) if len(sys.argv) > 3 else None)
        for k, y in enumerate(tr):
            print(k, y[:3], y[3:], view(m, n, y, 0)[0], view(m, n, y, 1)[0])
        print(st, t, 'missing', sorted(set((r, c) for r in range(m) for c in range(n)) - vis))
