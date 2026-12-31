import sys, time
sys.path.insert(0, 'search/datta-lower')
from search import *
k = int(sys.argv[1]); n = int(sys.argv[2])
t0 = time.time(); tot = 0
for st in starts(n, k):
    out = []
    solve(n, st, {}, out)
    tot += len(out)
    print(''.join(map(str, st)), len(out), round(time.time() - t0, 1), flush=True)
    for r in out[:5]:
        print('  SOLVER', sorted(r.items()), flush=True)
print('k', k, 'n', n, 'solvers', tot, flush=True)
