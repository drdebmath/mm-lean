"""Independent referee evaluator for the scaled middle lemma (two virtual robots, K visitors).

A lane is a cyclic list of moves (pos, dt): from the previous position go linearly to pos in
time dt (dt >= |dpos|; dt > |dpos| with equal positions is a wait).  The lane is periodic with
period = sum dt.  Two lanes, lane 2 shifted by phi.  Lanes must have commensurable periods; we
unroll both over a common horizon.

mu_b(b) = sup over half-open windows (t, t+mu] of the length needed to see K distinct segments
visiting b.  Visits are discrete for generic b (no flat pieces at b); candidates for t are
visit times (the window starts just after a visit).
"""
import numpy as np
from fractions import Fraction

def waypoints(lane, reps, t0=0.0):
    """unroll lane reps times; returns list of (t,p) waypoints"""
    pts = [(t0, lane[-1][0])]
    t = t0
    for _ in range(reps):
        for p, dt in lane:
            prev = pts[-1][1]
            assert dt >= abs(p - prev) - 1e-12, (p, prev, dt)
            t += dt
            pts.append((t, p))
    return pts

def segments_visits(pts, b):
    """return list of (seg_id, visit time) and segment info.  seg ids increase in time."""
    out = []
    seg = -1
    inside = False
    for (ta, pa), (tb, pb) in zip(pts[:-1], pts[1:]):
        # piece interior is in (0,1) unless both endpoints at same boundary (wait) or flat at boundary
        if pa == pb:
            if 0 < pa < 1:
                if not inside:
                    seg += 1; inside = True
                if abs(pa - b) < 1e-15: raise ValueError('flat at level')
            else:
                inside = False
            continue
        if pa in (0.0, 1.0):
            seg += 1; inside = True
        elif not inside:
            seg += 1; inside = True
        lo, hi = min(pa, pb), max(pa, pb)
        if lo < b < hi:
            out.append((seg, ta + (b - pa) / (pb - pa) * (tb - ta)))
        if pb in (0.0, 1.0):
            inside = False
    return out

def mu_level(lanes_pts, b, K, tmin, tmax):
    """lanes_pts: list of unrolled waypoint lists.  Returns sup_t (K-th distinct segment's next
    visit after t) - t for t in [tmin, tmax) (window starts just after a visit)."""
    visits = []  # (time, global seg id)
    off = 0
    for pts in lanes_pts:
        sv = segments_visits(pts, b)
        if sv:
            visits += [(t, off + s) for s, t in sv]
            off += max(s for s, _ in sv) + 1
    visits.sort()
    T = np.array([v[0] for v in visits]); S = np.array([v[1] for v in visits])
    best = 0.0
    cand = [i for i in range(len(T)) if tmin <= T[i] < tmax]
    if not cand:
        return np.inf
    for i in cand:
        t = T[i]
        seen = set(); j = i + 1
        while j < len(T) and len(seen) < K:
            if T[j] > t:
                seen.add(S[j])
            j += 1
        if len(seen) < K:
            return np.inf
        best = max(best, T[j - 1] - t)
    return best

def lane_period(lane):
    return sum(dt for _, dt in lane)

def evaluate(l1, l2, phi, K=5, levels=None, nper=None):
    P1, P2 = lane_period(l1), lane_period(l2)
    # common period: assume rational ratio with small denominators
    r = Fraction(P1 / P2).limit_denominator(12)
    P = P1 * r.denominator  # = P2 * r.numerator
    assert abs(P - P2 * r.numerator) < 1e-9
    reps = 3
    w1 = waypoints(l1, int(round(P / P1)) * reps + 2, 0.0)
    w2 = waypoints(l2, int(round(P / P2)) * reps + 2, -P2 + (phi % P2))
    if levels is None:
        levels = (np.arange(400) + 0.5) / 400 + 1e-7
    res = np.array([mu_level([w1, w2], b, K, P, 2 * P) for b in levels])
    return res.max(), levels, res, P

# building blocks (unit speed): positions only
def X(): return [(1.0, 1.0)]
def Y(): return [(0.0, 1.0)]
def L(D): return [(D, D), (0.0, D)]
def R(D): return [(1 - D, D), (1.0, D)]
def W(p, w): return [(p, w)]
