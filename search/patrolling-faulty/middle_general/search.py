"""Random-restart local search over two periodic virtual robots for K distinct visitors.
Usage: search.py K seed seconds.  Looks for schedules with max_b mu_b below m+1."""
import sys, time, random
from vev import evaluate, lane_len

def rand_lane(R):
    n = R.randint(2, 7)
    wp = []
    for _ in range(n):
        u = R.random()
        x = 0.0 if u < 0.25 else 1.0 if u < 0.5 else R.random()
        w = 0.0 if R.random() < 0.7 else R.random()*0.5
        wp.append((x, w))
    if all(0 < x < 1 for x, _ in wp):
        wp[0] = (0.0, wp[0][1])
    return wp

def perturb(R, s):
    l1, l2, ph = [list(s[0]), list(s[1]), s[2]]
    lane = l1 if R.random() < 0.5 else l2
    i = R.randrange(len(lane)); x, w = lane[i]
    k = R.random()
    if k < 0.4:
        x = min(1.0, max(0.0, x + R.gauss(0, 0.08)))
    elif k < 0.6:
        w = max(0.0, w + R.gauss(0, 0.08))
    elif k < 0.7:
        x = R.choice([0.0, 1.0, R.random()])
    elif k < 0.8 and len(lane) < 9:
        lane.insert(i, (R.random(), 0.0)); return (l1, l2, ph)
    elif k < 0.85 and len(lane) > 2:
        lane.pop(i); return (l1, l2, ph)
    else:
        ph = ph + R.gauss(0, 0.1)
    lane[i] = (x, w)
    return (l1, l2, ph)

def score(s, K, nb=150):
    l1, l2, ph = s
    P = max(lane_len(l1), lane_len(l2))
    if P <= 0: return 1e9
    return evaluate(l1, l2, ph % P, K, nb=nb, cap=6*K)[0]

if __name__ == '__main__':
    K = int(sys.argv[1]); R = random.Random(int(sys.argv[2])); T = float(sys.argv[3])
    m = (K-1)//2; t0 = time.time(); best = (1e9, None); npat = 0
    while time.time()-t0 < T:
        s = (rand_lane(R), rand_lane(R), R.random()*4); v = score(s, K); npat += 1
        stall = 0
        while stall < 300 and time.time()-t0 < T:
            s2 = perturb(R, s); v2 = score(s2, K)
            if v2 <= v: 
                if v2 < v - 1e-9: stall = 0
                s, v = s2, v2
            stall += 1
        vf = score(s, K, nb=2000)
        if vf < best[0]:
            best = (vf, s); print(f'{time.time()-t0:7.1f}s pattern {npat}: {vf:.6f}', s, flush=True)
    print('patterns', npat, 'best', best[0], 'target', m+1)
