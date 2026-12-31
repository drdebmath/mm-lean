"""Exact evaluator of the excursion relaxation of the middle lemma for r = 2 robots.
Scale D = 1, M = [0,1].  A schedule is two *lanes* (any closed-interval schedule with
occupancy <= 2 splits into two lanes).  Lane = list of (gap, waypoints): the lane idles for
`gap`, then an excursion follows the unit-speed polygon `waypoints` (first and last waypoint
in {0,1}).  Lane 2 is shifted by `phase`.  The schedule is periodic with period
P = max(lane lengths) (the shorter lane idles at its end).
Requirement: for every b in [0,1] and every t, at least K distinct excursions (or robots,
if `rid` is given) visit b during [t, t+mu].  mu_b = max over visits v of the K-th smallest
(next visit of W strictly after v) - v.  Returns max_b mu_b over a b-grid plus breakpoints.
Side counts: an excursion from the left takes a robot out of the left pool, one ending on the
left returns it; the pools (in excess of f+1) must stay >= 0; their sum + occupancy = 2.
"""
import numpy as np

def plen(w):
    return sum(abs(w[i+1]-w[i]) for i in range(len(w)-1))

def build(lanes, phase):
    """returns list of excursions (t0, waypoints, lane) and period P"""
    L = [sum(g + plen(w) for g, w in lane) for lane in lanes]
    P = max(L)
    exs = []
    for li, lane in enumerate(lanes):
        t = phase if li == 1 else 0.0
        for g, w in lane:
            t += g
            exs.append((t, w, li))
            t += plen(w)
    return exs, P

def side_ok(exs, P):
    """minimal violation of the pool constraints (0 = feasible), and balance."""
    nx = sum(1 for _, w, _ in exs if w[0] == 0 and w[-1] == 1)
    ny = sum(1 for _, w, _ in exs if w[0] == 1 and w[-1] == 0)
    if nx != ny:
        return 1e9
    ev = []
    for t0, w, _ in exs:
        t1 = t0 + plen(w)
        ev.append(((t0 % P), 1, -1 if w[0] == 0 else 0, -1 if w[0] == 1 else 0))  # start
        ev.append(((t1 % P), 0, 1 if w[-1] == 0 else 0, 1 if w[-1] == 1 else 0))  # end (first)
    ev.sort()
    # pools l, r with l + r + inM = 2 ; track l relative
    l = 0; r = 0; lo_l = 0; lo_r = 0
    for _, _, dl, dr in ev:
        l += dl; r += dr
        lo_l = min(lo_l, l); lo_r = min(lo_r, r)
    # initial pools l0 = -lo_l, r0 = -lo_r are needed; their sum + initial occupancy must be <= 2
    occ0 = sum(1 for t0, w, _ in exs if (t0 % P) > ((t0 + plen(w)) % P) or plen(w) >= P)
    need = -lo_l - lo_r + occ0
    return max(0, need - 2)

def visits(t0, w, b, eps=1e-12):
    out = []; t = t0
    for i in range(len(w)-1):
        a, c = w[i], w[i+1]; L = abs(c-a)
        if min(a, c) - eps <= b <= max(a, c) + eps:
            out.append(t + (abs(b-a) if L > 0 else 0.0))
        t += L
    return out

def mu_b(exs, P, b, K):
    """each excursion in each period is a distinct excursion (id = (j, period))"""
    per = []
    for j, (t0, w, _) in enumerate(exs):
        v = visits(t0, w, b)
        if v:
            per.append(v)
    if not per:
        return 1e9
    reps = K + 2
    lists = [np.array(sorted(x + rr*P for x in v)) for v in per for rr in range(-1, reps + 1)]
    starts = np.unique(np.concatenate([a[(a >= 0) & (a < P + 1e-12)] for a in lists]))
    if len(lists) < K:
        return 1e9
    worst = 0.0
    for v in starts:
        nxt = []
        for a in lists:
            k = np.searchsorted(a, v + 1e-11, side='left')
            if k < len(a): nxt.append(a[k] - v)
        nxt.sort()
        worst = max(worst, nxt[K-1] if len(nxt) >= K else 1e9)
    return worst

def bgrid(exs, n=201):
    s = set(np.linspace(0, 1, n))
    for _, w, _ in exs:
        for x in w:
            s |= {x, min(1.0, x + 1e-9), max(0.0, x - 1e-9)}
    return sorted(s)

def evaluate(lanes, phase, K, n=201, retb=False):
    exs, P = build(lanes, phase)
    if P <= 0:
        return 1e9
    pen = side_ok(exs, P)
    if pen > 0:
        return 1e6 + pen
    best = 0.0; bb = None
    for b in bgrid(exs, n):
        m = mu_b(exs, P, b, K)
        if m > best:
            best, bb = m, b
    return (best, bb) if retb else best
