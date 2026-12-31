"""Python wrapper for the zigzag idle-time evaluator (idle.c)."""
import ctypes, os, numpy as np
_lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "libidle.so"))
_d = ctypes.POINTER(ctypes.c_double)
_lib.idle.restype = ctypes.c_double
_lib.idle.argtypes = [ctypes.c_int, ctypes.c_int, _d, _d, _d, ctypes.c_int, _d, ctypes.c_double, _d]

def _p(x): return np.ascontiguousarray(x, dtype=float).ctypes.data_as(_d)

def idle(a, b, th, f, pts, H, per_point=False):
    a, b, th, pts = (np.ascontiguousarray(v, dtype=float) for v in (a, b, th, pts))
    out = np.zeros(len(pts))
    w = _lib.idle(len(a), f, _p(a), _p(b), _p(th), len(pts), _p(pts), H, _p(out))
    return (w, out) if per_point else w

def theorem1(k, f):
    """Czyzowicz et al. 2017, Theorem 1: two end groups of ceil(f/2), one big tour."""
    c = -(-f // 2); r = k - 2 * c; L = c / (k - 2 * c)
    a, b, th = [], [], []
    for j in range(c):  # left end tour
        a.append(0); b.append(L); th.append(j * 2 * L / c)
    for j in range(c):
        a.append(1 - L); b.append(1); th.append(j * 2 * L / c)
    for j in range(r):
        a.append(0); b.append(1); th.append(j * 2 / r)
    return np.array(a), np.array(b), np.array(th)

if __name__ == "__main__":
    pts = np.linspace(0, 1, 401)
    for k, f in [(5, 1), (7, 1), (7, 2), (8, 2), (10, 2), (9, 3), (11, 4), (5, 0), (3, 0)]:
        a, b, th = theorem1(k, f)
        w = idle(a, b, th, f, pts, 40.0)
        print(k, f, "thm1 idle", round(w, 5), "UB formula", 2 * (f // 2 + 1) / (k - 2 * (-(-f // 2))), "LB", (f + 1) / (k - f - 1))
