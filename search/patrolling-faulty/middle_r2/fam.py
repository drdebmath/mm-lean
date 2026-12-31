"""Structured families: two alternating lanes plus shallow bounces near the boundaries,
optimised by Nelder-Mead over depths, gaps and the phase."""
import numpy as np, itertools, time, sys
from scipy.optimize import minimize
from ev import evaluate
K = 3
X = lambda: [0.0, 1.0]; Y = lambda: [1.0, 0.0]
def B(side, h): s = 0.0 if side == 'L' else 1.0; return [s, abs(s - h), s]
def mk(words, x):
    # x: phase, then per bounce a depth
    ph = abs(x[0]); i = 1; lanes = []
    for w in words:
        lane = []
        for c in w:
            if c == 'X': lane.append((0.0, X()))
            elif c == 'Y': lane.append((0.0, Y()))
            else: lane.append((0.0, B(c, float(np.clip(abs(x[i]), 0, 1))))); i += 1
        lanes.append(lane)
    return lanes, ph
def obj(words, x): l, ph = mk(words, x); return evaluate(l, ph, K, n=41)
rng = np.random.default_rng(0)
fams = [('XYL', 'XY'), ('XYL', 'XYL'), ('XYR', 'XYL'), ('XLYR', 'XY'), ('XLYR', 'XLYR'), ('XRYL', 'XLYR'),
        ('XLY', 'YRX'), ('XY', 'YLX'), ('XYLR', 'XY'), ('XLLY', 'XY')]
t0 = time.time()
for words in fams:
    nb = sum(c in 'LR' for w in words for c in w)
    best = (1e9, None)
    for trial in range(4):
        x0 = np.concatenate([[rng.random()*2], rng.random(nb)*0.5])
        r = minimize(lambda x: obj(words, x), x0, method='Nelder-Mead', options={'maxiter': 250})
        if r.fun < best[0]: best = (r.fun, r.x)
    l, ph = mk(words, best[1])
    print(words, round(evaluate(l, ph, K, n=801), 5), np.round(np.abs(best[1]), 3), round(time.time()-t0), flush=True)
