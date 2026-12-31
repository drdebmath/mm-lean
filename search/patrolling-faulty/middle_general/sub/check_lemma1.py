"""Randomised check of Lemma 1 (word-cost inequality) on random unit-speed polygonal paths with waits.
For consecutive b-visiting segments S_0..S_p of one robot:
 f(S_p) - l(S_0) >= p + (1-2b)*delta(w) + sum_inner_bounces(2D-1) + W_missing + sum_inner_crossing_hovers."""
import random
def path(R, n):
    wp = [(0.0, 0.0)]
    for _ in range(n):
        u = R.random()
        x = 0.0 if u < 0.2 else 1.0 if u < 0.4 else R.random()
        w = 0.0 if R.random() < 0.7 else R.random() * 0.3
        wp.append((x, w))
    # piecewise linear: list of (t, x) breakpoints
    pts = []; t = 0.0; x0 = wp[0][0]
    pts.append((t, x0))
    for x, w in wp[1:]:
        t += abs(x - pts[-1][1]); pts.append((t, x))
        if w > 0: t += w; pts.append((t, x))
    return pts
def segments(pts):
    # touches: times where x in {0,1}; segments between consecutive touch-intervals
    segs = []; cur = None
    for i in range(len(pts) - 1):
        (ta, xa), (tb, xb) = pts[i], pts[i + 1]
        ina = 0 < xa < 1; inb = 0 < xb < 1
        if not ina and cur is None and (inb or (xa != xb)):
            cur = {'start': ta, 'side0': 'L' if xa == 0 else 'R', 'pieces': []}
        if cur is not None:
            cur['pieces'].append((ta, xa, tb, xb))
            if not inb and tb > ta and (xb in (0.0, 1.0)) and (i + 1 < len(pts)):
                cur['end'] = tb; cur['side1'] = 'L' if xb == 0 else 'R'; segs.append(cur); cur = None
    return [s for s in segs if 'end' in s and s['end'] > s['start']]
def visits(seg, b):
    vs = []
    for ta, xa, tb, xb in seg['pieces']:
        lo, hi = min(xa, xb), max(xa, xb)
        if lo <= b <= hi:
            if xa == xb: vs += [ta, tb]
            else: vs.append(ta + (b - xa) / (xb - xa) * (tb - ta))
    return vs
def depth(seg):
    xs = [x for p in seg['pieces'] for x in (p[1], p[3])]
    return max(xs) if seg['side0'] == 'L' else 1 - min(xs)
R = random.Random(7); nchk = 0; worst = 1e9
for trial in range(400):
    pts = path(R, 60); segs = segments(pts)
    for _ in range(30):
        b = R.uniform(0.02, 0.98)
        vis = [(s, visits(s, b)) for s in segs]
        bv = [(s, min(v), max(v)) for s, v in vis if v]
        if len(bv) < 2: continue
        i = R.randrange(len(bv) - 1); p = R.randint(1, min(6, len(bv) - 1 - i))
        run = bv[i:i + p + 1]
        w = [run[k][0]['side1'] for k in range(p)]  # side of turn k+1 = exit side of S_k
        nR = w.count('R'); nL = w.count('L')
        runs = [w[0]] + [w[k] for k in range(1, p) if w[k] != w[k - 1]]
        delta = runs.count('R') - runs.count('L')
        sur = 0.0; hov = 0.0
        for k in range(1, p):
            s, f, l = run[k]
            if s['side0'] == s['side1']: sur += 2 * depth(s) - 1
            else: hov += l - f
        t0, t1 = run[0][2], run[-1][1]
        miss = sum(s['end'] - s['start'] for s in segs if s['start'] >= t0 and s['end'] <= t1
                   and not visits(s, b))
        lhs = t1 - t0; rhs = p + (1 - 2 * b) * delta + sur + miss + hov
        nchk += 1; worst = min(worst, lhs - rhs)
print('checks', nchk, 'min(lhs-rhs)', round(worst, 9))
