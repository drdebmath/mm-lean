"""Random starts only (no Theorem 1 seed) for full_search.py; uses a smoothed objective
(average of the 5 worst points) so that local search can move from infeasible starts."""
import numpy as np, sys, time
sys.argv = [sys.argv[0], sys.argv[1] if len(sys.argv) > 1 else "5", "0"]
import full_search as fs
SECS = 150; t0 = time.time(); best = 1e9; vals = []
pts = np.linspace(0, 1, 41)
def score(s):
    per = sorted((fs.idle(s, [p], 16.0, 6.0) for p in pts), reverse=True)
    return per[0] + 0.1*np.mean(per[:5])
while time.time() - t0 < SECS:
    s = fs.rand_strat(); val = score(s); sc = 0.15
    while sc > 3e-3 and time.time() - t0 < SECS:
        imp = False
        for _ in range(12):
            s2 = fs.perturb(s, sc); v2 = score(s2)
            if v2 < val - 1e-12: s, val, imp = s2, v2, True
        if not imp: sc /= 2
    true = fs.idle(s, pts, 16.0, 6.0); vals.append(true)
    if true < best:
        best = true; print(f"coarse {true:.4f} fine {fs.idle(s, np.linspace(0,1,401), 40, 10):.4f}", flush=True)
print("runs", len(vals), "best", best, "median", np.median(vals))
