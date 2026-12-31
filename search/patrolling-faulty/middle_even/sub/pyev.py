"""Small pure-python evaluator at one level b, returning per-anchor window lengths.
Lanes: cyclic list of (position, wait) waypoints at unit speed, as in vev.py.
Segments = pieces between touches of {0,1}; every segment of every period is distinct."""
import numpy as np
from common import lane_len

def pieces(wp, P, phase=0.0, periods=(-3, 6)):
    # build breakpoints over one period, padded, shifted
    n = len(wp); pts = []; t = 0.0; L = lane_len(wp); extra = P - L
    for i, (x, w) in enumerate(wp):
        if i == n-1: w = w + extra
        pts.append((t, x))
        if w > 0: pts.append((t+w, x))
        t += w + abs(wp[(i+1) % n][0]-x)
    out = []
    for p in range(*periods):
        for j in range(len(pts)):
            ta, xa = pts[j]; tb, xb = pts[j+1] if j+1 < len(pts) else (P, pts[0][1])
            out.append((ta + p*P + phase, xa, tb + p*P + phase, xb))
    return out

def visits(wp, P, b, phase=0.0, lane=0, periods=(-3, 6)):
    """list of (time, segment id, lane, direction) for visits of level b"""
    pc = pieces(wp, P, phase, periods)
    seg = 0; res = []
    for (ta, xa, tb, xb) in pc:
        if xa <= 1e-12 or xa >= 1-1e-12:
            seg += 1
        if abs(xb-xa) < 1e-15:
            if abs(xa-b) < 1e-15: res.append((ta, (lane, seg), 0))
            continue
        lo, hi = min(xa, xb), max(xa, xb)
        if lo <= b <= hi:
            tv = ta + (b-xa)/(xb-xa)*(tb-ta)
            res.append((tv, (lane, seg), 1 if xb > xa else -1))
    return res

def windows(l1, l2, phase, K, b):
    P = max(lane_len(l1), lane_len(l2))
    v = visits(l1, P, b, 0.0, 0) + visits(l2, P, b, phase, 1)
    v.sort()
    out = []
    for i, (t, s, d) in enumerate(v):
        if t < 0 or t >= P: continue
        seen = set(); res = None
        for (t2, s2, d2) in v[i+1:]:
            if t2 <= t + 1e-13: continue
            seen.add(s2)
            if len(seen) == K: res = t2 - t; break
        out.append((t, s, d, res))
    return P, out
