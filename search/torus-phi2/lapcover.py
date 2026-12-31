"""Lemma L (full lines): for every meeting branch, the lap that follows covers
each of its three lines completely, on every torus whose sides exceed the
window, once the travel segment is joined with the nodes visited by the
meeting before the lap (this branch) and by the meeting after it (every branch).
Work in the frame of the next approach: triple (0,0),(0,2),(1,1) travelling
East, landmark at (XAPP, nd), XAPP = 4 (environment variable XAPP, default 6 in macro2.py;
run with XAPP=4).  Only the laps after A-type meetings (approach dy in {0, 2})
are claimed full; misses after B-type meetings (dy in {-2, 4}) are listed but
not used, and do not make the check fail."""
import sys
from macro3 import run
from macro2 import S0, classify, XAPP
from common import D4

after = {}
for dy in [0, 2, -2, 4]:
    br = run(dy)
    after[dy] = frozenset.intersection(*[v for _, _, v, _ in br])
ok = True
for dy in [0, 2, -2, 4]:
    for cl, c, vis, t in run(dy):
        nd, d, L = cl[1], cl[2], cl[3]
        tri = [p for p in c if p != L]
        for g in D4:
            if g(d) != (1, 0): continue
            tri2 = [g(p) for p in tri]
            mx = min(x for x, _ in tri2); my = min(y for _, y in tri2)
            if sorted((x-mx, y-my) for x, y in tri2) == sorted(S0) and g(L)[1] - my == nd: break
        gl = g(L); sh = (gl[0] - XAPP, my)
        f = lambda p: (g(p)[0] - sh[0], g(p)[1] - sh[1])
        before = {f(p) for p in vis}
        exitpos = [f(p) for p in tri]
        cov = before | after[nd]
        for (ex, ey) in exitpos:
            app = [p for p in S0 if p[1] == ey][0]
            window = [(x, ey) for x in range(app[0] + 1, ex)]
            miss = [p for p in window if p not in cov]
            if miss:
                if dy in (0, 2): ok = False
                print('approach dy', dy, '-> next dy', nd, 'row', ey, 'window', app[0] + 1, '..', ex - 1, 'MISSING', miss)
        wmax = max(ex for ex, _ in exitpos)
print(('PASS: laps after A-type meetings (dy in {0,2}) are all full' if ok else 'FAIL: a lap after an A-type meeting misses a node'), '; laps after B-type meetings (dy in {-2,4}): misses listed above (not used); max exit x', wmax)
