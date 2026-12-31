"""Full-model search, k = 7, f = 2: each robot walks its own closed polygonal cycle of
waypoints at constant speed v_i <= 1 with its own phase (so hand-offs between intervals,
intermediate-depth turns in the middle, and robots of different periods are all allowed).
Idle at p (late times only) = max over visits e of the time from e to the (f+1)-st distinct
robot visiting p strictly after e.  Theorem B predicts >= 0.8.  Any candidate below 0.8 is
re-evaluated on a fine grid and a long horizon."""
import numpy as np, sys, time
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
K, F = 7, 2; SECS = float(sys.argv[2]) if len(sys.argv) > 2 else 120

def visit_times(w, v, ph, p, H):
    """times in [0,H] at which the cycle w (closed), speed v, phase ph, is at p."""
    w = np.asarray(w); seg = np.abs(np.roll(w, -1) - w); L = seg.sum()
    if L < 1e-9: return np.array([0.0]) if abs(w[0]-p) < 1e-12 else np.array([])
    T = L / v; out = []
    cum = np.concatenate([[0], np.cumsum(seg)])[:-1]
    for a, b, c0 in zip(w, np.roll(w, -1), cum):
        if min(a, b) <= p <= max(a, b) and a != b:
            out.append((c0 + abs(p - a)) / v)
    out = np.array(out)
    if len(out) == 0: return out
    base = (out - ph) % T
    n = int(H / T) + 2
    allt = (base[None, :] + T*np.arange(n)[:, None]).ravel()
    return allt[allt <= H]

def idle(strat, pts, H, H0):
    worst = 0.0
    for p in pts:
        ev = []
        for i, (w, v, ph) in enumerate(strat):
            for t in visit_times(w, v, ph, p, H): ev.append((t, i))
        ev.sort()
        if not ev: return 1e9
        ts = np.array([e[0] for e in ev]); ids = [e[1] for e in ev]
        # also the window starting at H0 itself
        starts = [j for j in range(len(ev)) if H0 <= ts[j] <= H - 3]
        for j in starts:
            seen = set(); tj = ts[j]; got = None
            for q in range(j+1, len(ev)):
                if ts[q] <= tj + 1e-12: continue
                seen.add(ids[q])
                if len(seen) == F + 1: got = ts[q]; break
            if got is None: return 1e9
            worst = max(worst, got - tj)
            if worst > 2: return worst
    return worst

def thm1():
    c = 1; r = K - 2*c; L = c/(K - 2*c)
    s = [([0.0, L], 1.0, 0.0), ([1 - L, 1.0], 1.0, 0.0)]
    s += [([0.0, 1.0], 1.0, 2*j/r) for j in range(r)]
    return s

def rand_strat():
    s = []
    for _ in range(K):
        nw = rng.integers(2, 5)
        s.append((list(rng.random(nw)), float(rng.uniform(0.6, 1.0)), float(rng.uniform(0, 4))))
    return s

def perturb(s, sc):
    out = []
    for w, v, ph in s:
        w2 = [float(np.clip(x + rng.normal(0, sc)*(rng.random() < .4), 0, 1)) for x in w]
        v2 = float(np.clip(v + rng.normal(0, sc)*(rng.random() < .3), 0.05, 1))
        out.append((w2, v2, ph + rng.normal(0, sc)*(rng.random() < .4)))
    return out

pts = np.linspace(0, 1, 41); H0, H = 6.0, 16.0
print("thm1 coarse", idle(thm1(), pts, H, H0), "fine", idle(thm1(), np.linspace(0, 1, 401), 40, 10), flush=True)
t0 = time.time(); best = 1e9; n = 0
starts = [thm1()]
while time.time() - t0 < SECS:
    s = starts.pop() if starts else rand_strat(); n += 1
    val = idle(s, pts, H, H0); sc = 0.1
    while sc > 2e-3 and time.time() - t0 < SECS:
        imp = False
        for _ in range(12):
            s2 = perturb(s, sc); v2 = idle(s2, pts, H, H0)
            if v2 < val - 1e-12: s, val, imp = s2, v2, True
        if not imp: sc /= 2
    if val < best:
        best = val
        fine = idle(s, np.linspace(0, 1, 401), 40, 10)
        print(f"run {n}: coarse {val:.4f} fine {fine:.4f}", flush=True)
print("runs", n, "best coarse", best)
