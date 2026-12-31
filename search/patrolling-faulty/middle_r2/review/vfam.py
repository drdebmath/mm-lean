"""Structured scan: each lane = X, right bounces R(h_i), Y, left bounces L(g_j) (0-2 each side),
depths in a grid, lane 2 either a copy shifted by a phase or the mirror image; 60 s budget."""
import itertools, random, time
from vev import mu, lane_times
rng = random.Random(7); t0 = time.time(); best = 9; n = 0
deps = [0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8]
while time.time() - t0 < 60:
    hs = [rng.choice(deps) for _ in range(rng.randint(0, 2))]
    gs = [rng.choice(deps) for _ in range(rng.randint(0, 2))]
    lane = [(0.0, 0.0), (1.0, 0.0)]
    for h in hs: lane += [(1 - h, 0.0), (1.0, 0.0)]
    lane += [(0.0, 0.0)]
    for g in gs: lane += [(g, 0.0), (0.0, 0.0)]
    lane = lane[:-1] if lane[-1] == (0.0, 0.0) and len(lane) > 1 else lane
    P = lane_times(lane)[-1][0]
    other = lane if rng.random() < 0.5 else [(1 - x, w) for x, w in lane]
    ph = rng.random() * P
    v, b = mu([lane, other], ph, nb=201)
    n += 1
    if v < best:
        best = v; print("%.5f b=%.3f hs=%s gs=%s mirror=%s ph=%.3f" % (v, b, hs, gs, other is not lane, ph), flush=True)
print("scanned", n, "best", best)
