from rev import *
# family 1: X,Y alternation vs mirror
l = X() + Y()
m, lv, r, P = evaluate(l, [(0.0,1.0),(1.0,1.0)], 0.0)
print('fam1 mirror', m, 'at', lv[r.argmax()])
for h in (0.3, 0.5, 0.7):
    l = X() + R(h) + Y() + L(1 - h) + X() + Y()   # starts at 0? lane[-1] = Y end at 0, first X from 0
    m, lv, r, P = evaluate(l, l, lane_period(l) / 2)
    print('fam2 h', h, 'P', P, 'max', m, 'min level', r.min())
