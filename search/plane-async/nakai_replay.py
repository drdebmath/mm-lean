# Exact event-level replay of Nakai, Sudo, Wada 2021 (arXiv 2109.12289), Algorithm 4
# "3-color-Gather-in-ASYNC" = SIM-for-Unfair[ElectOneLDS] (Alg. 1, 2) until onLDS, then
# LUMI-Gather-in-ASYNC (Alg. 5).  Colours S, M, E (S initial).
#
# Event model (as MobilityMatters' ERun): look i (snapshot of all positions and colours),
# compute i (new colour written at compute; target = the computed destination, possibly cut
# by the adversary, non-rigid: at least DELTA travelled unless the destination is nearer),
# progress i (the robot is seen half-way to its stop point), arrive i.
# View: own position, own colour, the SET of (position, colour) pairs (no multiplicity).
# Chirality: the algorithm reads orientation only through ccw order (invariant under
# rotations and scaling), so frames are irrelevant for it.
#
# Usage: python3 nakai_replay.py [n] [runs] [seed]
from fractions import Fraction as Fr
import random, sys
sys.set_int_max_str_digits(0)
from collections import Counter

S, M, E = 'S', 'M', 'E'
DELTA = Fr(1, 4)
UNDEF_EX = []
UNDEF = Counter()   # snapshots that no line of the pseudocode covers (reading flags)

def sub(a, b): return (a[0]-b[0], a[1]-b[1])
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def mul(k, a): return (k*a[0], k*a[1])
def cross(a, b): return a[0]*b[1]-a[1]*b[0]
def dot(a, b): return a[0]*b[0]+a[1]*b[1]
def d2(a, b): return dot(sub(a, b), sub(a, b))
def mid(a, b): return ((a[0]+b[0])/2, (a[1]+b[1])/2)
def orient(a, b, c): return cross(sub(b, a), sub(c, a))

def collinear(pts):
    pts = list(pts)
    if len(pts) <= 2: return True
    a = pts[0]; b = next((p for p in pts if p != a), None)
    return all(orient(a, b, c) == 0 for c in pts)

def hull(pts):
    """Strict convex hull vertices, counter-clockwise."""
    P = sorted(set(pts))
    if len(P) <= 2: return P
    lo, up = [], []
    for p in P:
        while len(lo) >= 2 and orient(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up) >= 2 and orient(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]

def on_seg(p, a, b):
    return orient(a, b, p) == 0 and dot(sub(p, a), sub(p, b)) <= 0

# ---------------------------------------------------------------- ElectOneLDS (Alg. 2)
def elect(own, pts):
    """Destination of ElectOneLDS for a robot at own (pts: set of occupied points)."""
    V = hull(pts); k = len(V)
    edges = [(V[j], V[(j+1) % k]) for j in range(k)]
    L = [d2(a, b) for a, b in edges]
    sym = len(set(L)) == 1
    cen = (sum(v[0] for v in V)/k, sum(v[1] for v in V)/k)
    isv = lambda p: p in V
    one = lambda p: any(on_seg(p, a, b) for a, b in edges) and not isv(p)
    if sym: contr = all(isv(p) or p == cen for p in pts)
    else: contr = all(isv(p) or one(p) for p in pts)
    if sym:
        if contr: return own if own == cen else cen
        return own if (isv(own) or own == cen) else cen
    if not contr:
        if isv(own): return own
        best = min(d2(own, v) for v in V)
        near = [v for v in V if d2(own, v) == best]
        if len(near) > 1: UNDEF['nearest-vertex tie'] += 1
        return near[0]
    # contractible, asymmetric: contract the rightmost edge of each run of minimum edges.
    # Edge j = (V[j], V[j+1]) ccw; seen from inside, V[j] is its right vertex and the run's
    # rightmost edge is its first edge in ccw order.
    m = min(L); ismin = [l == m for l in L]
    chosen = [j for j in range(k) if ismin[j] and not ismin[(j-1) % k]]
    for j in chosen:
        a, b = edges[j]
        if on_seg(own, a, b) and own != a: return a
    return own

# --------------------------------------------------------- the line: colour-configurations
class Line:
    def __init__(self, snap):
        pts = sorted({p for p, _ in snap})
        self.pts = pts
        if len(pts) == 1:
            self.p = self.q = pts[0]; self.inner = []
        else:
            a = pts[0]; u = sub(pts[-1], a)
            key = lambda x: dot(sub(x, a), u)
            pts.sort(key=key); self.p, self.q = pts[0], pts[-1]; self.inner = pts[1:-1]
        self.cols = {x: {c for p, c in snap if p == x} for x in pts}
        self.m = mid(self.p, self.q)
    def num(self, c): return sum(1 for x in self.pts if c in self.cols[x])
    def colset(self): return set().union(*self.cols.values())
    def k(self): return len(self.pts)
    def isend(self, x): return x == self.p or x == self.q
    def nearest(self, x):
        a, b = d2(x, self.p), d2(x, self.q)
        if a < b: return self.p
        if b < a: return self.q
        return None   # the midpoint: tie

def lumi(own, oc, snap, tie):
    """LUMI-Gather-in-ASYNC (Alg. 5); returns (colour, destination)."""
    Lc = Line(snap); cs = Lc.colset(); k = Lc.k()
    pn = Lc.nearest(own)
    if pn is None: pn = Lc.p if tie else Lc.q
    stay = (oc, own)
    if cs == {S}:
        if k == 1: return stay
        if k == 2: return (M, Lc.m)
        return (oc, pn) if not Lc.isend(own) else stay
    if cs == {S, M}:
        if Lc.num(S) == 1:
            return (E, own) if oc == S else stay
        sp = [x for x in Lc.pts if S in Lc.cols[x]]
        if Lc.num(S) == 2 and all(Lc.isend(x) for x in sp) and oc == S:
            return (M, Lc.m)
        if Lc.num(S) >= 2 and oc == S: return (M, own)
        return stay
    if cs == {S, E}:
        if k == 2:
            return (S, own) if oc == E else stay
        if k == 3 and Lc.cols[Lc.inner[0]] == {E}:
            if Lc.num(E) > 1 and Lc.isend(own) and oc == E: return (S, own)
            if all(Lc.cols[x] == {S} for x in (Lc.p, Lc.q)) and oc == S: return (M, own)
            return stay
        UNDEF['S,E other'] += 1
        return stay
    if cs == {M}: return (E, own)
    if cs == {M, E}:
        if Lc.num(E) == 1 and k >= 2:
            pE = next(x for x in Lc.pts if E in Lc.cols[x])
            return (oc, pE) if own != pE else stay
        return (E, own) if oc == M else stay
    if cs == {E}:
        if k == 1: return stay
        if k == 2: return (S, own)
        if k == 3 and Lc.inner[0] == Lc.m:
            return (S, own) if Lc.isend(own) else stay
        return (oc, Lc.m) if not Lc.isend(own) else stay
    if cs == {S, M, E}:
        nonM = [x for x in Lc.pts if Lc.cols[x] & {S, E}]
        if len(nonM) == 1 and oc == S: return (E, own)
        if (k == 3 and Lc.cols[Lc.inner[0]] == {E} and Lc.isend(own) and oc == S
                and all(E not in Lc.cols[x] for x in (Lc.p, Lc.q))):
            return (M, own)
        if oc != S: return stay
        UNDEF['S,M,E other (S robot)'] += 1
        if len(UNDEF_EX) < 6: UNDEF_EX.append((own, oc, sorted((tuple(map(str,q)), c) for q, c in snap)))
        return stay
    UNDEF['colour set ' + str(sorted(cs))] += 1
    return stay

def sim_elect(own, oc, snap):
    """SIM-for-Unfair[ElectOneLDS] (Alg. 1)."""
    cs = {c for _, c in snap}
    if cs == {S}:
        d = elect(own, {p for p, _ in snap})
        return (M, d) if d != own else (oc, own)
    if cs == {S, M}: return (M, own)
    if cs in ({M}, {M, E}): return (E, own)
    if cs in ({E}, {S, E}): return (S, own)
    UNDEF['SIM colours S,M,E'] += 1
    return (oc, own)

def alg(own, oc, snap, tie=True):
    pts = {p for p, _ in snap}
    if not collinear(pts): return sim_elect(own, oc, snap)
    return lumi(own, oc, snap, tie)

# ------------------------------------------------------------------- the event engine
class St:
    def __init__(s, pos, col): s.pos = list(pos); s.col = list(col); s.ph = [('idle',)]*len(pos)
    def key(s): return (tuple(s.pos), tuple(s.col), tuple(s.ph))
    def snap(s): return frozenset(zip(s.pos, s.col))

def stop_points(a, b):
    """Possible stop points of a move a -> b: b, and cuts at 1/2, 1/4 of the way when the
    travelled distance is still at least DELTA (non-rigid)."""
    out = [b]
    for f in (Fr(1, 2), Fr(1, 4)):
        c = add(a, mul(f, sub(b, a)))
        if c != a and d2(a, c) >= DELTA*DELTA: out.append(c)
    return out

def events(s):
    ev = []
    for i, ph in enumerate(s.ph):
        if ph[0] == 'idle': ev.append(('look', i))
        elif ph[0] == 'looked': ev.append(('compute', i))
        else:
            ev.append(('arrive', i))
            if s.pos[i] != ph[1]: ev.append(('progress', i))
    return ev

def apply(s, e, rng, choose_stop=None):
    kind, i = e
    if kind == 'look': s.ph[i] = ('looked', s.pos[i], s.col[i], s.snap())
    elif kind == 'compute':
        _, own, oc, sn = s.ph[i]
        tie = rng.random() < .5
        nc, d = alg(own, oc, sn, tie)
        s.col[i] = nc
        opts = stop_points(s.pos[i], d)
        y = choose_stop(opts) if choose_stop else rng.choice(opts)
        s.ph[i] = ('moving', y)
    elif kind == 'progress':
        s.pos[i] = mid(s.pos[i], s.ph[i][1])
    elif kind == 'arrive':
        s.pos[i] = s.ph[i][1]; s.ph[i] = ('idle',)

def quiescent(s):
    if any(ph[0] != 'idle' for ph in s.ph): return False
    sn = s.snap()
    for i in range(len(s.pos)):
        for tie in (True, False):
            nc, d = alg(s.pos[i], s.col[i], sn, tie)
            if nc != s.col[i] or d != s.pos[i]: return False
    return True

def gathered(s): return len(set(s.pos)) == 1

def run(start, rng, maxev=20000, bias=None):
    s = St(start, [S]*len(start)); trace = []
    for t in range(maxev):
        if quiescent(s): return ('gathered' if gathered(s) else 'STUCK'), s, trace
        if gathered(s) and all(ph[0] != 'moving' or ph[1] == s.pos[0] for ph in s.ph) and \
                all(ph[0] != 'looked' or alg(ph[1], ph[2], ph[3])[1] == s.pos[0] for ph in s.ph) \
                and all(alg(s.pos[i], s.col[i], s.snap())[1] == s.pos[i] for i in range(len(s.pos))):
            return 'gathered', s, trace
        ev = events(s)
        # fairness proxy: pick uniformly, with a bias (if given) towards the slow robot
        e = rng.choice(ev) if not bias else bias(s, ev, rng)
        apply(s, e, rng); trace.append(e)
    return 'LONG', s, trace

def sched_stale(s, ev, rng):
    # looks first, computes late, arrivals last: maximal staleness
    w = {'look': 8, 'compute': 1, 'progress': 2, 'arrive': 1}
    return rng.choices(ev, [w[e[0]] for e in ev])[0]

def sched_slow(s, ev, rng):
    # robot 0 is slow (fair: still scheduled with small probability)
    return rng.choices(ev, [0.05 if e[1] == 0 else 1 for e in ev])[0]

def sched_lock(s, ev, rng):
    # FSYNC rounds: while some robot is moving, arrive (lowest index); otherwise, while some
    # robot holds a snapshot, compute; otherwise every robot looks (one after the other)
    arr = [e for e in ev if e[0] == 'arrive']
    com = [e for e in ev if e[0] == 'compute']
    if com and not getattr(s, 'looking', False): return com[0]
    if not com and arr: s.looking = False; return arr[0]
    lk = [e for e in ev if e[0] == 'look']
    if lk: s.looking = True; return lk[0]
    s.looking = False
    return com[0] if com else arr[0]

SCHED = {'uniform': None, 'stale': sched_stale, 'slow': sched_slow, 'lock': sched_lock}

def rnd_pt(rng, R=8): return (Fr(rng.randint(-R, R)), Fr(rng.randint(-R, R)))

def starts(n, rng, cnt):
    out = []
    for _ in range(cnt):
        kind = rng.random()
        if kind < .5: pts = [rnd_pt(rng) for _ in range(n)]
        elif kind < .7:   # collinear
            a, b = rnd_pt(rng), rnd_pt(rng)
            pts = [add(a, mul(Fr(rng.randint(0, 6), 6), sub(b, a))) for _ in range(n)]
        elif kind < .85:  # towers
            base = [rnd_pt(rng) for _ in range(2)]
            pts = [rng.choice(base) for _ in range(n)]
        else:             # symmetric shapes: squares/rhombi for n = 4, isoceles for 3
            c = rnd_pt(rng); u = (Fr(rng.randint(1, 4)), Fr(rng.randint(0, 3)))
            rot = lambda v: (-v[1], v[0])
            if n == 4: pts = [add(c, u), add(c, rot(u)), sub(c, u), sub(c, rot(u))]
            else: pts = [add(c, u), sub(c, u), add(c, mul(Fr(rng.randint(1, 3)), rot(u)))]
        out.append(pts)
    return out

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    R = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(seed)
    res = Counter(); bad = []
    for st in starts(n, rng, R):
        for name, sc in SCHED.items():
          for rep in range(2):
            r, s, tr = run(st, rng, bias=sc)
            res[(name, r)] += 1
            if r != 'gathered' and len(bad) < 5: bad.append((st, r, s.key(), tr[-40:]))
    print('n', n, dict(res)); print('undefined-case flags', dict(UNDEF))
    for x in UNDEF_EX: print('  undefined example', x)
    for b in bad:
        print('START', [tuple(map(str, p)) for p in b[0]], b[1])
        print('  end', [(tuple(map(str, p)), c) for p, c in zip(b[2][0], b[2][1])])
        print('  last events', b[3])
