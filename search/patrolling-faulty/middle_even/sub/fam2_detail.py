from pyev import *
names0 = {1:'X', 2:'R(h)', 3:'Y', 4:'L(1-h)', 5:"X'", 0:"Y'"}
def lane(h, g): return [(0.0,0),(1.0,0),(1-h,0),(1.0,0),(0.0,0),(g,0),(0.0,0),(1.0,0)]
import sys
h = float(sys.argv[1]); bs = [float(x) for x in sys.argv[2:]]
l = lane(h, 1-h)
for b in bs:
    P = lane_len(l)
    v = visits(l, P, b, 0.0, 0) + visits(l, P, b, 3.0, 1); v.sort()
    print('h', h, 'b', b)
    for i, (t, s, d) in enumerate(v):
        if t < 0 or t >= P: continue
        seen = []; res = None
        for (t2, s2, d2) in v[i+1:]:
            if t2 <= t + 1e-13: continue
            if s2 not in seen: seen.append(s2)
            if len(seen) == 5: res = t2 - t; break
        lab = lambda s: ('A' if s[0]==0 else 'B') + names0[s[1] % 6]
        print('  anchor t=%.3f %s dir%+d  window %.3f  visitors: %s' % (t, lab(s), d, res, ' '.join(lab(x) for x in seen)), '<--' if res > 3-1e-9 else '')
