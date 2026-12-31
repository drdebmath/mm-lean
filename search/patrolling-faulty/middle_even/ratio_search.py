"""Search two periodic lanes with UNEQUAL periods in ratio p:q (p,q small), K=5, for mu < 3.
Lane i is repeated (q or p times) so both have the common period; every copy's segments are
distinct visitors (exact evaluator vev.c).  Usage: ratio_search.py seed seconds"""
import sys, os, time, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'middle_general'))
from vev import evaluate, lane_len
seed, secs = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(seed)
RATIOS = [(1, 2), (2, 3), (1, 3), (3, 4), (3, 5)]
def rand_lane(n):
    pts = [rng.choice([0.0, 1.0, rng.random()]) for _ in range(n)]
    if 0.0 not in pts: pts[0] = 0.0
    if 1.0 not in pts: pts[-1] = 1.0
    return [(x, rng.random()*0.3 if rng.random() < 0.3 else 0.0) for x in pts]
def build(l1, l2, p, q, ph):
    L1, L2 = lane_len(l1), lane_len(l2)
    P = max(L1 / p, L2 / q)          # base unit; lane1 period p*P, lane2 q*P
    a = l1[:-1] + [(l1[-1][0], l1[-1][1] + p*P - L1)]
    b = l2[:-1] + [(l2[-1][0], l2[-1][1] + q*P - L2)]
    return a * q, b * p, ph * p * q * P
def val(state, nb=60):
    l1, l2, p, q, ph = state
    a, b, phase = build(l1, l2, p, q, ph)
    if lane_len(a) > 40: return 99.0
    return evaluate(a, b, phase, 5, nb=nb, cap=12.0)[0]
def perturb(state):
    l1, l2, p, q, ph = state
    l1 = [(min(1, max(0, x + rng.gauss(0, .05))) if 0 < x < 1 else x, max(0, w + rng.gauss(0, .02)) if w > 0 or rng.random() < .05 else 0.0) for x, w in l1]
    l2 = [(min(1, max(0, x + rng.gauss(0, .05))) if 0 < x < 1 else x, max(0, w + rng.gauss(0, .02)) if w > 0 or rng.random() < .05 else 0.0) for x, w in l2]
    return (l1, l2, p, q, (ph + rng.gauss(0, .03)) % 1.0)
t0 = time.process_time(); best = (99, None); n = 0
while time.process_time() - t0 < secs:
    p, q = rng.choice(RATIOS)
    s = (rand_lane(rng.randint(2, 6)), rand_lane(rng.randint(2, 6)), p, q, rng.random())
    v = val(s); n += 1
    for _ in range(60):
        s2 = perturb(s); v2 = val(s2)
        if v2 <= v: s, v = s2, v2
    vf = val(s, nb=400)
    if vf < best[0]: best = (vf, s); print('new best', round(vf, 6), (s[2], s[3]), flush=True)
print('patterns', n, 'best', best[0]); print(best[1])
