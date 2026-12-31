"""Random-restart local search for a two-lane schedule beating mu = (K+1)/2 (r = 2).
usage: search.py seed K seconds"""
import numpy as np, sys, time
from ev import evaluate
rng = np.random.default_rng(int(sys.argv[1]))
K = int(sys.argv[2]); SECS = float(sys.argv[3])
TARGET = (K + 1) / 2

def rand_exc(kind):
    nt = int(rng.integers(0, 3))
    if kind == 'X': return [0.0] + list(rng.random(nt)) + [1.0]
    if kind == 'Y': return [1.0] + list(rng.random(nt)) + [0.0]
    nt = 1 + 2*int(rng.integers(0, 2))
    s = 0.0 if kind == 'L' else 1.0
    return [s] + list(rng.random(nt)) + [s]

def rand_lanes():
    # total crossings balanced; each lane a random word
    while True:
        lanes = []
        for _ in range(2):
            n = int(rng.integers(1, 5))
            word = list(rng.choice(list('XYLR'), size=n, p=[.35, .35, .15, .15]))
            lanes.append([(float(rng.random()*0.2*(rng.random() < .3)), rand_exc(k)) for k in word])
        nx = sum(1 for l in lanes for _, w in l if w[0] == 0 and w[-1] == 1)
        ny = sum(1 for l in lanes for _, w in l if w[0] == 1 and w[-1] == 0)
        if nx == ny and nx > 0:
            return lanes, float(rng.random()*3)

def perturb(lanes, phase, sc):
    new = []
    for lane in lanes:
        nl = []
        for g, w in lane:
            g2 = max(0.0, g + rng.normal(0, sc) * (rng.random() < .3))
            w2 = [w[0]] + [float(np.clip(x + rng.normal(0, sc), 0, 1)) for x in w[1:-1]] + [w[-1]]
            nl.append((g2, w2))
        new.append(nl)
    return new, max(0.0, phase + rng.normal(0, sc))

t0 = time.time(); best = 1e9; n = 0; nfeas = 0
while time.time() - t0 < SECS:
    lanes, ph = rand_lanes(); val = evaluate(lanes, ph, K, n=61); n += 1
    if val >= 1e6:
        continue
    nfeas += 1
    sc = 0.2
    while sc > 2e-3 and time.time() - t0 < SECS:
        imp = False
        for _ in range(12):
            l2, p2 = perturb(lanes, ph, sc); v2 = evaluate(l2, p2, K, n=61)
            if v2 < val - 1e-12:
                lanes, ph, val, imp = l2, p2, v2, True
        if not imp: sc /= 2
    fine = evaluate(lanes, ph, K, n=801)
    if fine < best:
        best = fine
        print(f"{fine:.6f} phase={ph:.4f}", [[(round(g, 3), [round(x, 3) for x in w]) for g, w in l] for l in lanes], flush=True)
print("patterns", n, "feasible", nfeas, "best", best, "target", TARGET)
