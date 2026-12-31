import sys
from sim import NEW_EXCL, step, canon, view
from validate_local import load
T = NEW_EXCL if sys.argv[1] == 'excl' else load(sys.argv[1])
m, n = int(sys.argv[2]), int(sys.argv[3])
x = tuple(map(int, sys.argv[4].split(',')))
N = int(sys.argv[5])
def show(x):
    g = [['.'] * n for _ in range(m)]
    g[x[0]][x[1]] = 'ab'[x[2]]
    g[x[3]][x[4]] = 'ab'[x[5]] if g[x[3]][x[4]] == '.' else 'T'
    return [''.join(r) for r in g]
hist = [x]
for t in range(N):
    x = step(m, n, x, T); hist.append(x)
W = int(sys.argv[6]) if len(sys.argv) > 6 else 12
for s in range(0, len(hist), W):
    blk = hist[s:s + W]
    print(' '.join('%-*d' % (n, s + i) for i in range(len(blk))))
    rows = [show(z) for z in blk]
    for r in range(m):
        print(' '.join(rows[i][r] for i in range(len(blk))))
    print()
