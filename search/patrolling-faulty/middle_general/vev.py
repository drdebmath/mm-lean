"""Python wrapper of vev.c: two periodic virtual robots (lanes), K distinct segments per window.
A lane is given as a cyclic list of (position, wait) waypoints, traversed at unit speed.
The two lanes are brought to a common period P (the shorter one waits extra at its last
waypoint); lane 2 is shifted by `phase`."""
import ctypes, os, numpy as np
_lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'libvev.so'))
_D = ctypes.POINTER(ctypes.c_double)
_lib.eval2.restype = ctypes.c_double
_lib.eval2.argtypes = [ctypes.c_int, _D, _D, ctypes.c_int, _D, _D, ctypes.c_double, ctypes.c_int,
                       ctypes.c_int, _D, ctypes.c_double, _D, _D]

def lane_len(wp):
    n = len(wp)
    return sum(w for _, w in wp) + sum(abs(wp[(i+1) % n][0]-wp[i][0]) for i in range(n))

def breakpoints(wp, P, phase=0.0):
    """breakpoints (t,x) over [0,P) of the lane padded to period P and shifted by phase"""
    n = len(wp); pts = []; t = 0.0
    L = lane_len(wp); extra = P - L
    for i, (x, w) in enumerate(wp):
        if i == n-1: w = w + extra
        pts.append((t, x))
        if w > 0: pts.append((t+w, x))
        t += w + abs(wp[(i+1) % n][0]-x)
    # shift by phase: x(t) -> x(t - phase)
    sh = [((tt + phase) % P, x) for tt, x in pts]
    # the value at time 0 after shifting
    def val(tq):
        tq = (tq - phase) % P
        for j in range(len(pts)):
            ta, xa = pts[j]; tb, xb = pts[j+1] if j+1 < len(pts) else (P, pts[0][1])
            if ta <= tq <= tb:
                return xa if tb == ta else xa + (xb-xa)*(tq-ta)/(tb-ta)
        return pts[0][1]
    sh = sorted(set((round(tt, 15), x) for tt, x in sh))
    if not sh or sh[0][0] > 1e-15:
        sh = [(0.0, val(0.0))] + sh
    # clamp exact boundary values
    t = np.array([a for a, _ in sh]); x = np.array([min(1.0, max(0.0, b)) for _, b in sh])
    return t, x

def bgrid(lanes_bp, n=400):
    bs = set(np.linspace(0, 1, n+1)[1:-1].tolist()) | {1e-6, 1-1e-6, 0.5, 0.5-1e-9, 0.5+1e-9}
    for t, x in lanes_bp:
        for v in x:
            for d in (-1e-9, 1e-9):
                if 0 < v+d < 1: bs.add(v+d)
    return np.array(sorted(bs))

def evaluate(l1, l2, phase, K, nb=400, cap=50.0, per_b=False):
    P = max(lane_len(l1), lane_len(l2))
    t1, x1 = breakpoints(l1, P); t2, x2 = breakpoints(l2, P, phase)
    bs = bgrid([(t1, x1), (t2, x2)], nb)
    out = np.zeros(len(bs)); ab = ctypes.c_double()
    c = lambda a: np.ascontiguousarray(a, dtype=np.float64).ctypes.data_as(_D)
    a1, b1, a2, b2, cb = [np.ascontiguousarray(a, dtype=np.float64) for a in (t1, x1, t2, x2, bs)]
    r = _lib.eval2(len(a1), c(a1), c(b1), len(a2), c(a2), c(b2), P, K, len(cb), c(cb), cap,
                   ctypes.byref(ab), out.ctypes.data_as(_D))
    if per_b: return r, ab.value, bs, out
    return r, ab.value

if __name__ == '__main__':
    alt = [(0.0, 0.0), (1.0, 0.0)]          # X then Y, back to back
    mir = [(1.0, 0.0), (0.0, 0.0)]
    for K in (3, 5, 7):
        m = (K-1)//2
        print('K', K, 'target m+1 =', m+1)
        print('  mirrored alternation', evaluate(alt, mir, 0.0, K))
        print('  alternation alone (+ idle lane)', evaluate(alt, [(0.0, 2.0)], 0.0, K))
        for ph in (0.37, 0.5, 1.0):
            print('  two alternations, phase', ph, evaluate(alt, alt, ph, K))
        for h in (0.5, 0.6, 0.7):
            l = [(0.0, 0), (1.0, 0), (1-h, 0), (1.0, 0), (0.0, 0), (1-h, 0)]
            P = lane_len(l)
            print('  X R(h) Y L(1-h) vs half shift, h', h, evaluate(l, l, P/2, K))
