"""Simulation of Algorithm 1 (Shrink) of Di Luna et al. (Inf. Comput. 2017)
under a NON-RIGID SSYNC scheduler with an unknown delta.

Floating point with tolerance EPS for collinearity tests.  Safety checks per round:
  * collision (two robots at the same point),
  * a robot with light Vertex that is not a strict vertex of the global hull,
  * a robot that terminates while the configuration is not mutually visible.
Liveness: count rounds until all robots terminate (cap MAXR).
Adversaries for the stop point of a move of length L:
  'early'  : stop after exactly delta when L > delta (as early as allowed),
  'random' : stop at a uniform point of [min(delta,L), L],
  'rigid'  : no stops (sanity check).
"""
import math, random, sys

EPS = 1e-9
HALF = 0.5

def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def on_open_segment(p, a, b):
    if abs(cross(a, b, p)) > EPS * max(1.0, math.dist(a, b)):
        return False
    d = (p[0]-a[0])*(b[0]-a[0]) + (p[1]-a[1])*(b[1]-a[1])
    L2 = (b[0]-a[0])**2 + (b[1]-a[1])**2
    return EPS < d < L2 - EPS

def visible(pos, i):
    out = []
    for j in range(len(pos)):
        if j == i: continue
        if not any(on_open_segment(pos[k], pos[i], pos[j]) for k in range(len(pos)) if k not in (i, j)):
            out.append(j)
    return out

def hull_strict(points):
    """indices of strict hull vertices, counter-clockwise (monotone chain, drops collinear)."""
    idx = sorted(range(len(points)), key=lambda k: points[k])
    if len(idx) <= 1: return idx
    def chain(seq):
        h = []
        for k in seq:
            while len(h) >= 2 and cross(points[h[-2]], points[h[-1]], points[k]) <= EPS * 1.0:
                h.pop()
            h.append(k)
        return h
    lo = chain(idx); up = chain(idx[::-1])
    return lo[:-1] + up[:-1]

def is_segment(points):
    a = points[0]
    far = max(points, key=lambda q: math.dist(a, q))
    return all(abs(cross(a, far, q)) <= EPS * max(1.0, math.dist(a, far)) for q in points)

def in_interior(points, k):
    hv = hull_strict(points)
    if k in hv: return False
    m = len(hv)
    for t in range(m):
        a, b = points[hv[t]], points[hv[(t+1) % m]]
        if abs(cross(a, b, points[k])) <= EPS * max(1.0, math.dist(a, b)):
            return False  # on boundary
    return True

def compute(pos, light, i, rng, mirror):
    """returns (action, dest, newlight). action in {'stay','move','term'}"""
    V = visible(pos, i)
    me = pos[i]
    P = [me] + [pos[j] for j in V]
    ids = [i] + V
    if len(P) == 3 and is_segment(P):
        a, b = P[1], P[2]
        dx, dy = b[0]-a[0], b[1]-a[1]
        n = math.hypot(dx, dy); s = rng.choice([-1, 1]) * rng.uniform(0.05, 0.5) * min(math.dist(me, a), math.dist(me, b))
        return 'move', (me[0] - s*dy/n, me[1] + s*dx/n), light[i]
    hv = hull_strict(P)
    if 0 in hv:
        if all(light[j] == 'V' for j in V):
            return 'term', me, 'V'
        if len(P) <= 2:
            return 'stay', me, 'V'
        k = hv.index(0)
        ccw = P[hv[(k+1) % len(hv)]]; cw = P[hv[(k-1) % len(hv)]]
        if mirror: ccw, cw = cw, ccw   # no chirality: adversary picks handedness
        a = (ccw[0]-me[0], ccw[1]-me[1]); b = (cw[0]-me[0], cw[1]-me[1])
        det = a[0]*b[1] - a[1]*b[0]
        u = (a[0]*HALF, a[1]*HALF); g = HALF
        for q in P[1:]:
            r = (q[0]-me[0], q[1]-me[1])
            al = (r[0]*b[1] - r[1]*b[0]) / det
            be = (a[0]*r[1] - a[1]*r[0]) / det
            s = al + be
            if s < g - EPS:
                u, g = r, s
            elif abs(s - g) <= EPS and math.dist(r, b) < math.dist(u, b) - EPS:
                u = r
        v = (g*b[0], g*b[1])
        d = ((u[0]+v[0])*HALF + me[0], (u[1]+v[1])*HALF + me[1])
        return 'move', d, 'V'
    if all(light[j] == 'V' for j in V) and in_interior(P, 0):
        m = len(hv); t = rng.randrange(m)
        a, b = P[hv[t]], P[hv[(t+1) % m]]
        return "move", ((a[0]+b[0])*HALF, (a[1]+b[1])*HALF), light[i]
    return 'stay', me, light[i]

def mutually_visible(pos):
    n = len(pos)
    return all(len(visible(pos, i)) == n-1 for i in range(n))

def run(pos, delta, adv, rng, maxr=3000, act='random'):
    n = len(pos); light = ['O']*n; term = [False]*n
    stops = 0
    for r in range(maxr):
        if all(term): return ('ok', r, stops)
        alive = [i for i in range(n) if not term[i]]
        if act == 'all': S = alive
        else:
            S = [i for i in alive if rng.random() < 0.5] or [rng.choice(alive)]
        plans = {i: compute(pos, light, i, rng, rng.random() < 0.5) for i in S}
        new = list(pos)
        for i, (actn, d, lt) in plans.items():
            light[i] = lt
            if actn == 'term':
                term[i] = True
                if not mutually_visible(pos):
                    return ('BAD-term', r, stops)
            elif actn == 'move':
                L = math.dist(pos[i], d)
                if adv == 'rigid' or L <= delta: lam = 1.0
                elif adv == 'early': lam = delta / L; stops += 1
                else:
                    lam = rng.uniform(delta / L, 1.0); stops += (lam < 1)
                new[i] = (pos[i][0] + lam*(d[0]-pos[i][0]), pos[i][1] + lam*(d[1]-pos[i][1]))
        pos = new
        for i in range(n):
            for j in range(i):
                if math.dist(pos[i], pos[j]) <= EPS: return ('BAD-collision', r, stops)
        hv = set(hull_strict(pos))
        for i in range(n):
            if light[i] == 'V' and i not in hv: return ('BAD-vertexlight', r, stops)
    return ('TIMEOUT', maxr, stops)

def gen(kind, n, rng):
    if kind == 'random':
        return [(rng.uniform(0, 10), rng.uniform(0, 10)) for _ in range(n)]
    if kind == 'collinear':
        xs = sorted(rng.sample(range(100), n)); return [(x/10, 0.0) for x in xs]
    if kind == 'grid':  # many collinearities
        pts = [(x*2.0, y*2.0) for x in range(4) for y in range(4)]
        return rng.sample(pts, n)
    if kind == 'symcentre':  # centrally symmetric with a centre robot (needs line 22)
        k = (n-1)//2; pts = [(0.0, 0.0)]
        for t in range(k):
            ang = math.pi * t / k + 0.1; rr = rng.uniform(3, 6)
            pts += [(rr*math.cos(ang), rr*math.sin(ang)), (-rr*math.cos(ang), -rr*math.sin(ang))]
        return pts
    if kind == 'deep':  # few hull robots, many internal robots
        pts = [(0, 0), (10, 0), (5, 9)]
        while len(pts) < n:
            pts.append((rng.uniform(3, 7), rng.uniform(1, 5)))
        return pts

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    rng = random.Random(seed)
    from collections import Counter
    tally = Counter(); worst = {}
    for kind in ['random', 'collinear', 'grid', 'symcentre', 'deep']:
        for n in [3, 4, 5, 6, 7, 8]:
            for adv in ['rigid', 'early', 'random']:
                for delta in [1e-3, 1e-2, 0.1, 1.0]:
                    if adv == 'rigid' and delta != 1.0: continue
                    for t in range(trials):
                        pos = gen(kind, n, rng)
                        for act in ['random', 'all']:
                            res, r, st = run(pos, delta, adv, rng, act=act)
                            tally[(res, adv)] += 1
                            key = (kind, adv, delta)
                            if res == 'ok': worst[key] = max(worst.get(key, 0), r)
                            else: print('NONOK', res, kind, n, adv, delta, act, r, st, pos, flush=True)
    for k, v in sorted(tally.items()): print(k, v)
    for k, v in sorted(worst.items()): print('max rounds', k, v)
