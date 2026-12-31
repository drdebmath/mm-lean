"""Summarise a run: maximal stretches in which the robots are adjacent ('pair') or apart ('split'),
with the configuration at the start of each stretch, until the cycle closes; then the cycle."""
import sys
from sim import NEW_EXCL, step, canon
from validate_local import load
T = NEW_EXCL if sys.argv[1] == 'excl' else load(sys.argv[1])
m, n = int(sys.argv[2]), int(sys.argv[3])
x = tuple(map(int, sys.argv[4].split(',')))
def adj(x): return abs(x[0]-x[3]) + abs(x[1]-x[4]) <= 1
seen = {}; hist = []
t = 0
while canon(x) not in seen:
    seen[canon(x)] = t; hist.append(x); x = step(m, n, x, T); t += 1
t0 = seen[canon(x)]
print('pre-period', t0, 'period', t - t0)
segs = []
cur = None
for i, z in enumerate(hist):
    k = 'P' if adj(z) else 'S'
    if cur is None or cur[0] != k:
        cur = [k, i, z, None]; segs.append(cur)
    cur[3] = z
for k, i, a, b in segs:
    print('%s t=%-5d %s -> %s' % (k, i, a, b))
