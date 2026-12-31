"""Referee's independent evaluator of the relaxed middle lemma (two 1-Lipschitz periodic
virtual robots, K distinct segments per window).  Written from scratch; imports nothing from
the author's code.  A lane is a cyclic list of (height, wait) pairs traversed at unit speed.
Both lanes are padded (a wait at a chosen waypoint) to a common period P; lane 2 is shifted by
`phase`.  mu = max over levels b of mu_b, mu_b = sup over window starts t of the length L
needed for (t, t+L] to contain visits of K distinct segments (segments = components of
{0<V<1}; a new segment after every touch of 0 or 1)."""
import ctypes, os, numpy as np
_lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'librev.so'))
_D = ctypes.POINTER(ctypes.c_double); _L = ctypes.POINTER(ctypes.c_long)
_lib.kth_span.restype = ctypes.c_double
_lib.kth_span.argtypes = [ctypes.c_int, _D, _L, ctypes.c_int, ctypes.c_double, ctypes.c_double]

def cyc_len(c):
    n = len(c)
    return sum(w for _, w in c) + sum(abs(c[(i+1) % n][0] - c[i][0]) for i in range(n))

def polygon(c, P, pad_at=0):
    """breakpoints (t, x) of one period [0, P] of lane c padded to period P"""
    L = cyc_len(c); extra = P - L; assert extra > -1e-12
    t = 0.0; T = []; X = []; n = len(c)
    for i, (x, w) in enumerate(c):
        if i == pad_at % n: w = w + max(0.0, extra)
        T.append(t); X.append(x)
        if w > 0: t += w; T.append(t); X.append(x)
        t += abs(c[(i+1) % n][0] - x)
    T.append(t); X.append(c[0][0])
    return np.array(T), np.clip(np.array(X), 0.0, 1.0)

def unroll(T, X, P, phase, nper):
    TT = np.concatenate([T[:-1] + k*P for k in range(nper)] + [T[-1:] + (nper-1)*P])
    XX = np.concatenate([X[:-1] for _ in range(nper)] + [X[-1:]])
    return TT + phase, XX

class Sched:
    def __init__(self, c1, c2, phase, pad1=0, pad2=0, P=None):
        P0 = max(cyc_len(c1), cyc_len(c2))
        self.P = P0 if P is None else max(P, P0)
        self.lanes = []
        for c, pad, ph in ((c1, pad1, 0.0), (c2, pad2, phase % self.P if self.P > 0 else 0)):
            T, X = polygon(c, self.P, pad)
            self.lanes.append((T, X, ph))
        self.heights = sorted(set(np.concatenate([l[1] for l in self.lanes]).tolist()))

    def mu_b(self, b, K, nper):
        ts = []; ss = []
        for li, (T, X, ph) in enumerate(self.lanes):
            TT, XX = unroll(T, X, self.P, ph, nper)
            x0 = XX[:-1]; x1 = XX[1:]
            touch = (XX == 0.0) | (XX == 1.0)
            sid = np.cumsum(touch)[:-1] + li * 10**9
            m = (x0 - b) * (x1 - b) < 0
            tc = TT[:-1][m] + (b - x0[m]) / (x1[m] - x0[m]) * (TT[1:][m] - TT[:-1][m])
            ts.append(tc); ss.append(sid[m])
        t = np.concatenate(ts); s = np.concatenate(ss)
        o = np.argsort(t, kind='stable'); t = np.ascontiguousarray(t[o]); s = np.ascontiguousarray(s[o], dtype=np.int64)
        lo = 2*self.P; hi = 3*self.P
        return _lib.kth_span(len(t), t.ctypes.data_as(_D), s.ctypes.data_as(_L), K, lo, hi)

    def levels(self, nb):
        bs = set(np.linspace(0, 1, nb+1)[1:-1].tolist()) | {1e-7, 1-1e-7, 0.5+1e-10, 0.5-1e-10}
        for h in self.heights:
            for d in (-1e-9, 1e-9):
                if 0 < h + d < 1: bs.add(h + d)
        bs = [b for b in bs if all(abs(b - h) > 1e-12 for h in self.heights)]
        return sorted(bs)

    def mu(self, K, nb=200, cap=60.0, ret_b=False):
        if self.P <= 0: return (1e18, None) if ret_b else 1e18
        nper = int(np.ceil(cap / self.P)) + 6
        best = -1; bb = None
        for b in self.levels(nb):
            v = self.mu_b(b, K, nper)
            if v > best: best, bb = v, b
            if best >= cap: break
        return (best, bb) if ret_b else best
