"""Independent check of the middle lemma (r = 1) in its excursion relaxation.
Scale D = 1. One robot at a time in M = [0,1]; crossings alternate X, Y, X, ...;
bounces (any depth, any number of interior turns) may be inserted; each excursion is a
unit-speed polygonal path from a boundary point to a boundary point.  Requirement
(chain condition, distinct excursions): for every b and every excursion V visiting b,
first visit of b by the K-th later excursion visiting b  -  last visit of b by V  <= mu.
The schedule is periodic (period = the pattern), so this is exact for the pattern.
Prints the smallest mu found; the lemma predicts mu >= 2m+2 = K+1."""
import numpy as np, sys, time
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
K = int(sys.argv[2]) if len(sys.argv) > 2 else 3
SECS = float(sys.argv[3]) if len(sys.argv) > 3 else 60

def excursion(start, end, turns):
    pts = [start] + list(turns) + [end]
    return pts

def build(pattern, gaps):
    """pattern: list of waypoint lists; returns list of (t0, waypoints) with durations."""
    t = 0.0; out = []
    for w, g in zip(pattern, gaps):
        out.append((t, w)); t += sum(abs(w[i+1]-w[i]) for i in range(len(w)-1)) + g
    return out, t

def visits(ex, b):
    """first and last visit time of b by excursion ex=(t0,wps), or None."""
    t0, w = ex; t = t0; first = last = None
    for i in range(len(w)-1):
        a, c = w[i], w[i+1]; L = abs(c-a)
        if min(a, c) - 1e-12 <= b <= max(a, c) + 1e-12:
            tv = t + (abs(b-a) if L > 0 else 0.0)
            if first is None: first = tv
            last = tv
        t += L
    return (first, last) if first is not None else None

def need(pattern, gaps, bs):
    exs, P = build(pattern, gaps)
    if max(sum(abs(w[i+1]-w[i]) for i in range(len(w)-1)) for w in pattern) > 50: return 1e9
    worst = 0.0
    for b in bs:
        v = [visits(e, b) for e in exs]; v = [x for x in v if x]
        n = len(v)
        if n == 0: return 1e9
        reps = K // n + 2
        allv = [(f + r*P, l + r*P) for r in range(reps+1) for (f, l) in v]
        for i in range(n):
            worst = max(worst, allv[i+K][0] - allv[i][1])
    return worst

def random_pattern(rng):
    nround = rng.integers(1, 3); pat = []
    side = 0.0
    for _ in range(2*nround):
        other = 1.0 - side
        nt = rng.integers(0, 3)
        pat.append(excursion(side, other, list(rng.random(nt))))   # crossing (maybe wiggly)
        side = other
        for _ in range(rng.integers(0, 3)):                         # bounces after it, either side
            s = float(rng.integers(0, 2)); nt = 1 + 2*rng.integers(0, 2)
            pat.append(excursion(s, s, list(rng.random(nt))))
    return pat

def bpoints(pattern):
    s = set(np.linspace(0, 1, 41))
    for w in pattern:
        for x in w: s |= {x, min(1, x+1e-9), max(0, x-1e-9)}
    return sorted(s)

def perturb(pattern, sc):
    new = []
    for w in pattern:
        w2 = [w[0]] + [float(np.clip(x + rng.normal(0, sc), 0, 1)) for x in w[1:-1]] + [w[-1]]
        new.append(w2)
    return new

t0 = time.time(); best = (1e9, None); n = 0
while time.time() - t0 < SECS:
    pat = random_pattern(rng); gaps = [0.0]*len(pat)
    val = need(pat, gaps, bpoints(pat)); n += 1
    sc = 0.2
    while sc > 2e-3 and time.time() - t0 < SECS:
        imp = False
        for _ in range(15):
            p2 = perturb(pat, sc); v2 = need(p2, gaps, bpoints(p2))
            if v2 < val - 1e-12: pat, val, imp = p2, v2, True
        if not imp: sc /= 2
    if val < best[0]:
        best = (val, pat)
        print(f"{val:.6f}", [[round(x, 3) for x in w] for w in pat], flush=True)
print("patterns", n, "best", best[0], "lemma bound", K+1)
