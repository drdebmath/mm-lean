from pyev import *
def lane(h, g): return [(0.0,0),(1.0,0),(1-h,0),(1.0,0),(0.0,0),(g,0),(0.0,0),(1.0,0)]
h = 0.25
l = lane(h, 1-h)
for b in (0.02, 0.3, 0.5, 0.8, 0.98):
    P, out = windows(l, l, 3.0, 5, b)
    print('b', b)
    for (t, s, d, res) in out:
        print('   t=%.3f lane=%d seg=%d dir=%+d  window=%.3f %s' % (t, s[0], s[1] % 6, d, res, '<-- tight' if res > 3 - 1e-9 else ''))
