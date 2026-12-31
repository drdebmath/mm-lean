"""Check the macro lemmas of found_6_10 for all parameters up to 24.
SR(c) = <(1,c),0,(1,c+1),1>   (S-run at row 1)
NR(c) = <(R-2,c),1,(R-2,c+1),0> (N-run at row R-2)
sig A B (r,c) = (B-1-c, r): A x B -> B x A."""
import sys
from sim import step
from validate_local import load
T = load(sys.argv[1] if len(sys.argv) > 1 else 'found_6_10.txt')
def SR(R, C, c): return (1, c, 0, 1, c + 1, 1)
def NR(R, C, c): return (R - 2, c, 1, R - 2, c + 1, 0)
def sig(A, B, x): return (B - 1 - x[1], x[0])
def siginv(A, B, y):  # inverse of sig A B : y on B x A grid
    return (y[1], B - 1 - y[0])
def norm(x): return x  # ordered states (robot labels matter up to swap)
def same(x, y): return x == y or x == y[3:] + y[:3]
def reach(R, C, x, y, maxt):
    for t in range(maxt + 1):
        if same(x, y): return t
        x2 = step(R, C, x, T)
        if x2[:2] == x2[3:5]: return 'tower'
        x = x2
    return None
bad = []; durs = set()
for R in range(3, 25):
    for C in range(5, 25):
        for c in range(1, C - 3):
            t = reach(R, C, SR(R, C, c), NR(R, C, C - 3 - c), 4 * (R + C))
            if t != R + C + 1: bad.append(('V1', R, C, c, t))
print('V1 failures:', bad[:20], len(bad))
bad = []; durs = {}
for R in range(2, 25):
    for C in range(4, 25):
        if R < 3: continue
        x = SR(R, C, C - 3)
        yy = NR(C, R, R - 4)   # on the C x R grid
        if R - 4 < 0: continue
        y = siginv(R, C, yy[0:2]) + (yy[2],) + siginv(R, C, yy[3:5]) + (yy[5],)
        t = reach(R, C, x, y, 6 * (R + C))
        durs[(R, C)] = t
        if not isinstance(t, int): bad.append((R, C, t))
print('T failures (R,C):', bad)
print('T durations - (R+C+1):', sorted(set((t - R - C - 1) for (R, C), t in durs.items() if isinstance(t, int))))
print({k: v - k[0] - k[1] - 1 for k, v in durs.items() if isinstance(v, int) and v - k[0] - k[1] - 1 != 0})
