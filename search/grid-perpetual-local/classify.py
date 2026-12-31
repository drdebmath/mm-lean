"""Along the cycle from X(R,C) = SR(C-3), print the times at which the state is a run start:
SR(c), NR(c) (V-runs of R x C) or Z-like H-run starts (images of NR/SR of the C x R grid under sig^-1)."""
import sys
from sim import step
from validate_local import load
T = load('found_6_10.txt')
def same(x, y): return x == y or x == y[3:] + y[:3]
def runs(R, C):
    out = {}
    for c in range(0, C - 1):
        out[('SR', c)] = (1, c, 0, 1, c + 1, 1)
        out[('NR', c)] = (R - 2, c, 1, R - 2, c + 1, 0)
    # H-runs: sig^-1 of the C x R grid's SR/NR: siginv(R,C,(y0,y1)) = (y1, C-1-y0)
    for c in range(0, R - 1):
        for nm, y in ((('HS', c)), (1, c, 0, 1, c + 1, 1)), ((('HN', c)), (C - 2, c, 1, C - 2, c + 1, 0)):
            out[nm] = (y[1], C - 1 - y[0], y[2], y[4], C - 1 - y[3], y[5])
    return out
R, C = int(sys.argv[1]), int(sys.argv[2])
x = (1, C - 3, 0, 1, C - 2, 1) if len(sys.argv) < 4 else tuple(map(int, sys.argv[3].split(',')))
rs = runs(R, C)
seen = {}
t = 0; last = 0
while True:
    k = x if x <= x[3:] + x[:3] else x[3:] + x[:3]
    if k in seen: print('cycle closes at', t, 'back to time', seen[k]); break
    seen[k] = t
    for nm, y in rs.items():
        if same(x, y): print(t, '(+%d)' % (t - last), nm); last = t
    x = step(R, C, x, T); t += 1
