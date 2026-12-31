"""Token form of the r = 2 relaxation: the two 'excess' robots of the side pools are two
virtual robots; each one's excursions chain (an excursion starts on the side where its
previous one ended).  So every lane below is a side-chained cyclic word, and every schedule
generated is feasible (pools never negative, occupancy <= 2).  Random chained words with
random depths, interior turns and waits, then local search.
usage: search2.py seed K seconds"""
import numpy as np, sys, time
from ev import evaluate
rng = np.random.default_rng(int(sys.argv[1]))
K = int(sys.argv[2]); SECS = float(sys.argv[3])

def chained_word(n):
    side = 0; word = []
    for i in range(n):
        last = (i == n - 1)
        opts = []
        if not last or side == 1: opts.append('C')        # crossing (must return to start side at the end)
        if not last or side == 0: opts.append('B')        # bounce keeps the side
        if last:
            opts = ['C'] if side == 1 else ['B']
        c = opts[rng.integers(len(opts))] if not last else opts[0]
        if c == 'C':
            word.append('X' if side == 0 else 'Y'); side = 1 - side
        else:
            word.append('L' if side == 0 else 'R')
    return word

def rand_exc(kind, wiggle):
    if kind in 'XY':
        nt = int(rng.integers(0, 3)) if wiggle else 0
        a, b = (0.0, 1.0) if kind == 'X' else (1.0, 0.0)
        return [a] + list(rng.random(nt)) + [b]
    s = 0.0 if kind == 'L' else 1.0
    nt = (1 + 2*int(rng.integers(0, 2))) if wiggle else 1
    return [s] + list(rng.random(nt)) + [s]

def rand_lanes():
    lanes = []
    for _ in range(2):
        while True:
            w = chained_word(int(rng.integers(2, 7)))
            if 'X' in w: break
        wig = rng.random() < 0.3
        lanes.append([(float(rng.random()*0.3*(rng.random() < .3)), rand_exc(k, wig)) for k in w])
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

t0 = time.time(); best = 1e9; n = 0; hist = []
while time.time() - t0 < SECS:
    lanes, ph = rand_lanes(); val = evaluate(lanes, ph, K, n=41); n += 1
    sc = 0.2
    while sc > 4e-3 and time.time() - t0 < SECS:
        imp = False
        for _ in range(10):
            l2, p2 = perturb(lanes, ph, sc); v2 = evaluate(l2, p2, K, n=41)
            if v2 < val - 1e-12:
                lanes, ph, val, imp = l2, p2, v2, True
        if not imp: sc /= 2
    fine = evaluate(lanes, ph, K, n=801); hist.append(fine)
    if fine < best:
        best = fine
        print(f"{fine:.6f} phase={ph:.4f}", [[(round(g, 3), [round(x, 3) for x in w]) for g, w in l] for l in lanes], flush=True)
h = np.array(hist)
print("patterns", n, "best", best, "target", (K+1)/2, "share within 1% of target", np.mean(h < (K+1)/2*1.01))
