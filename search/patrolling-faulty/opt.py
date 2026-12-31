"""Random-restart local search over zigzag strategies (each robot walks back and forth
over its own interval [a_i,b_i] at full speed, with its own phase).  Guides the conjecture
that Theorem 1 of Czyzowicz et al. (2017) is optimal for even f.  Small budget: one core."""
import sys, time, numpy as np
from zz import idle, theorem1

def score(x, k, f, pts, H):
    a = np.clip(x[:k], 0, 1); b = np.clip(x[k:2*k], 0, 1); th = x[2*k:]
    lo, hi = np.minimum(a, b), np.maximum(a, b)
    return idle(lo, hi, th, f, pts, H)

def search(k, f, seconds, rng, start=None):
    pts = np.linspace(0, 1, 61); H = 12.0
    best_x, best = None, np.inf
    t0 = time.time()
    while time.time() - t0 < seconds:
        if start is not None and best_x is None:
            a, b, th = start; x = np.concatenate([a, b, th]).astype(float)
        else:
            a = rng.uniform(0, 0.5, k); b = rng.uniform(0.5, 1, k)
            a[rng.random(k) < 0.5] = 0; b[rng.random(k) < 0.5] = 1
            x = np.concatenate([a, b, rng.uniform(0, 2, k)])
        s = score(x, k, f, pts, H); step = 0.1
        while step > 1e-3 and time.time() - t0 < seconds:
            improved = False
            for _ in range(30):
                y = x + rng.normal(0, step, len(x)) * (rng.random(len(x)) < 0.3)
                sy = score(y, k, f, pts, H)
                if sy < s - 1e-9: x, s, improved = y, sy, True
            if not improved: step /= 2
        if s < best: best, best_x = s, x.copy()
    # re-evaluate the winner on a finer grid and a longer horizon
    fine = score(best_x, k, f, np.linspace(0, 1, 801), 60.0)
    return best, fine, best_x

if __name__ == "__main__":
    rng = np.random.default_rng(1)
    for k, f, sec in [(3, 0, 20), (7, 2, 60), (8, 2, 60), (6, 2, 30)]:
        ub = 2 * (f // 2 + 1) / (k - 2 * (-(-f // 2))); lb = (f + 1) / (k - f - 1)
        s_rand, fine_rand, _ = search(k, f, sec, rng)
        s_thm, fine_thm, _ = search(k, f, sec / 3, rng, start=theorem1(k, f))
        print(f"k={k} f={f} LB={lb:.4f} UB(thm1)={ub:.4f} | random-start best coarse={s_rand:.4f} fine={fine_rand:.4f}"
              f" | from-thm1 coarse={s_thm:.4f} fine={fine_thm:.4f}", flush=True)
