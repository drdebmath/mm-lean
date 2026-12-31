"""Local search over two lanes made of n crossing pairs with shallow bounces (depth < 1/2)
inserted at chosen ends, plus waits; common period by padding; phase free. K = 5.
Purpose: see how close schedules WITHOUT deep bounces (all bounces shallow) get to 3."""
import sys, time
from common import *
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
budget = float(sys.argv[2]) if len(sys.argv) > 2 else 20.0

def build(spec):
    # spec: list of cycles; each cycle = (top_bounces [depths], bottom_bounces [depths], wtop, wbot)
    wp = []
    for (tb, bb, wt, wb) in spec:
        wp.append((0.0, wb))          # at bottom, wait
        wp.append((1.0, wt))          # X to top, wait
        for d in tb:                  # right bounces at top
            wp.append((1.0 - d, 0.0)); wp.append((1.0, 0.0))
        wp.append((0.0, 0.0))         # Y down
        for d in bb:
            wp.append((d, 0.0)); wp.append((0.0, 0.0))
    # remove consecutive duplicates of position with zero wait handled by evaluator fine
    return wp

def rand_spec():
    ncyc = rng.integers(1, 4)
    spec = []
    for _ in range(ncyc):
        tb = [float(rng.uniform(0.02, 0.48))] if rng.random() < 0.4 else []
        bb = [float(rng.uniform(0.02, 0.48))] if rng.random() < 0.4 else []
        spec.append((tb, bb, 0.0, 0.0))
    return spec

def perturb(spec, s):
    new = []
    for (tb, bb, wt, wb) in spec:
        tb = [min(0.49, max(0.005, d + rng.normal(0, s))) for d in tb]
        bb = [min(0.49, max(0.005, d + rng.normal(0, s))) for d in bb]
        wt = max(0.0, wt + rng.normal(0, s/2)) if rng.random() < 0.3 else wt
        wb = max(0.0, wb + rng.normal(0, s/2)) if rng.random() < 0.3 else wb
        new.append((tb, bb, wt, wb))
    return new

def val(s1, s2, ph):
    l1, l2 = build(s1), build(s2)
    return evaluate(l1, l2, ph, 5, nb=150)[0]

t0 = time.process_time(); best = (9, None); n = 0
while time.process_time() - t0 < budget:
    s1 = rand_spec(); s2 = rand_spec() if rng.random() < 0.5 else [(b, t, wb, wt) for (t, b, wt, wb) in s1]
    P = max(lane_len(build(s1)), lane_len(build(s2)))
    ph = float(rng.uniform(0, P)); cur = val(s1, s2, ph); sc = 0.1
    for it in range(150):
        c1, c2 = perturb(s1, sc), perturb(s2, sc)
        P = max(lane_len(build(c1)), lane_len(build(c2)))
        cph = (ph + rng.normal(0, sc)) % P
        v = val(c1, c2, cph)
        if v < cur: s1, s2, ph, cur = c1, c2, cph, v
        else: sc = max(0.003, sc*0.97)
    n += 1
    if cur < best[0]:
        best = (cur, (s1, s2, ph)); print('new best %.5f' % cur, s1, s2, round(ph, 4), flush=True)
s1, s2, ph = best[1]
print('patterns', n, 'best', best[0], 'recheck nb=1000:', evaluate(build(s1), build(s2), ph, 5, nb=1000)[0])
print('cpu', time.process_time() - t0)
