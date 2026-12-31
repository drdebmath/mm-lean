import sys
from sim import NEW_EXCL, step, canon, view
from validate_local import load
T = NEW_EXCL if sys.argv[1] == 'excl' else load(sys.argv[1])
m, n = int(sys.argv[2]), int(sys.argv[3])
x = tuple(map(int, sys.argv[4].split(',')))
N = int(sys.argv[5])
seen = {}
def adj(x): return abs(x[0]-x[3]) + abs(x[1]-x[4]) <= 1
prev_adj = False
for t in range(N):
    k = canon(x)
    if k in seen: print('period', t - seen[k], 'from', seen[k]); break
    seen[k] = t
    a = adj(x)
    vs = [view(m, n, x, i)[0] for i in range(2)]
    if a or prev_adj:
        print(t, x, vs)
    prev_adj = a
    x = step(m, n, x, T)
