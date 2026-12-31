"""Referee's independent evaluator for Theorem D (r = 2, K = 3), scale D = 1.

Two virtual robots V1, V2 : R -> [0,1], each a periodic unit-speed polygon with waits.
A lane is a list of (x, w): go at unit speed to x, then wait w there.  The lane is closed
(it returns to its first point) and must touch {0,1} at least once.  Both lanes are padded to a
common period P by a wait at the lane's first point, which must lie in {0,1}.
Segments = maximal time pieces with V in (0,1); a new segment id starts after every touch
(waypoint at 0 or 1).  Each period's segments are distinct.
mu(b) = sup_t [time from t until 3 distinct segments have visited b in (t, t+T]];
the sup is attained at t = a visit time.  We return max over a b-grid.
No side-pool constraint is imposed: Theorem D assumes only two 1-Lipschitz paths.
"""
import numpy as np

def lane_times(lane):
    """lane: list of (x, wait), first point = start; returns list of (t, x) knots for one cycle"""
    x0, w0 = lane[0]
    knots = [(0.0, x0)]
    t = 0.0
    if w0 > 0:
        t += w0; knots.append((t, x0))
    for x, w in lane[1:] + [(x0, 0.0)]:
        t += abs(x - knots[-1][1]); knots.append((t, x))
        if w > 0:
            t += w; knots.append((t, x))
    return knots

def unroll(knots, P, nper, phase):
    T = knots[-1][0]
    assert T <= P + 1e-12
    out = []
    for k in range(nper):
        base = k * P + phase
        for t, x in knots[:-1]:
            out.append((base + t, x))
        # pad wait at start point
        out.append((base + T, knots[-1][1]))
    out.append((nper * P + phase, knots[0][1]))
    return out

def visits(path, b, lane_id):
    """visit events (time, segid) at level b in (0,1) for a polygonal path (list of knots)"""
    ev = []
    seg = 0
    for i in range(len(path) - 1):
        (ta, xa), (tb, xb) = path[i], path[i + 1]
        if xa in (0.0, 1.0):
            seg += 1  # each touch starts a new segment (consecutive touches only waste ids)
        if xa == xb:
            if xa == b:
                ev.append((ta, (lane_id, seg))); ev.append((tb, (lane_id, seg)))
            continue
        lo, hi = min(xa, xb), max(xa, xb)
        if lo <= b <= hi:
            ev.append((ta + abs(b - xa), (lane_id, seg)))
    return ev

def mu_at(paths, b, tlo, thi, K=3):
    ev = []
    for li, p in enumerate(paths):
        ev += visits(p, b, li)
    ev.sort()
    times = [e[0] for e in ev]
    best = 0.0
    n = len(ev)
    cands = [tlo] + [v for v in times if tlo <= v <= thi]
    import bisect
    for v in cands:
        i = bisect.bisect_right(times, v) - 1
        seen = set()
        j = max(i + 1, 0)
        while j < n and times[j] <= v:
            j += 1
        while j < n:
            seen.add(ev[j][1])
            if len(seen) >= K:
                break
            j += 1
        if j >= n:
            return float('inf')
        best = max(best, times[j] - v)
    return best

def mu(lanes, phase=0.0, nb=401, nper=None, K=3, extra_b=()):
    ks = [lane_times(l) for l in lanes]
    for l in lanes:
        assert l[0][0] in (0.0, 1.0)
    P = max(k[-1][0] for k in ks)
    if P < 1e-9:
        return float("inf"), None
    if nper is None:
        nper = max(8, int(np.ceil(12.0 / P)) + 4)
    paths = [unroll(ks[0], P, nper, 0.0), unroll(ks[1], P, nper, phase % P)]
    tlo, thi = 2 * P, 3 * P
    bs = list(np.linspace(0, 1, nb)[1:-1]) + [1e-6, 1 - 1e-6] + [b for b in extra_b if 0 < b < 1]
    # breakpoints: turning heights +- eps
    hs = set()
    for l in lanes:
        for x, _ in l:
            if 0 < x < 1:
                hs.update([x - 1e-7, x + 1e-7])
    bs += [h for h in hs if 0 < h < 1]
    best, arg = 0.0, None
    for b in bs:
        m = mu_at(paths, b, tlo, thi, K)
        if m > best:
            best, arg = m, b
    return best, arg

if __name__ == "__main__":
    alt = [(0.0, 0.0), (1.0, 0.0)]
    print("mirror alternation", mu([alt, [(1.0, 0.0), (0.0, 0.0)]], 0.0))
    print("alternation, phase 0.37", mu([alt, alt], 0.37))
    one = [alt, [(0.0, 0.0)]]  # second lane parked at 0 (no segments)
    print("single lane alternation (K=3)", mu(one, 0.0))
    # tight family X, R(h), Y, L(1-h), V2 shifted half a period
    for h in (0.5, 0.6, 0.7):
        lane = [(0.0, 0), (1.0, 0), (1 - h, 0), (1.0, 0), (0.0, 0), (1 - h, 0)]
        P = lane_times(lane)[-1][0]
        print("tight family h=%.2f" % h, mu([lane, lane], P / 2))
