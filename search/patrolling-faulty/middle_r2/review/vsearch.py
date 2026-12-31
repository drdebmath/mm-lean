"""Random-restart local search for two virtual robots with mu < 2 (K = 3), using vev.py.
usage: python vsearch.py SEED SECONDS"""
import sys, time, random
from vev import mu

def rand_lane(rng):
    n = rng.randint(1, 7)
    start = rng.choice([0.0, 1.0])
    lane = [(start, rng.random() * 0.2 if rng.random() < 0.3 else 0.0)]
    for _ in range(n):
        r = rng.random()
        x = 0.0 if r < 0.2 else 1.0 if r < 0.4 else rng.random()
        w = rng.random() * 0.3 if rng.random() < 0.2 else 0.0
        lane.append((x, w))
    return lane

def perturb(lane, rng, s):
    lane = list(lane)
    i = rng.randrange(len(lane))
    x, w = lane[i]
    if i > 0 and 0 < x < 1:
        x = min(1.0, max(0.0, x + rng.gauss(0, s)))
        if x < 1e-3: x = 0.0
        if x > 1 - 1e-3: x = 1.0
    if rng.random() < 0.3:
        w = max(0.0, w + rng.gauss(0, s))
        if w < 1e-3: w = 0.0
    lane[i] = (x, w)
    return lane

def main():
    seed, secs = int(sys.argv[1]), float(sys.argv[2])
    rng = random.Random(seed)
    t0 = time.time(); best = (9e9, None); tried = 0
    while time.time() - t0 < secs:
        L = [rand_lane(rng), rand_lane(rng)]; ph = rng.random() * 4
        cur, _ = mu(L, ph, nb=61)
        if cur > 6:
            continue
        s = 0.1
        for it in range(150):
            L2 = [perturb(L[0], rng, s), perturb(L[1], rng, s)] if rng.random() < 0.5 else \
                 [perturb(L[0], rng, s), L[1]] if rng.random() < 0.5 else [L[0], perturb(L[1], rng, s)]
            ph2 = ph + rng.gauss(0, s) if rng.random() < 0.3 else ph
            v, _ = mu(L2, ph2, nb=61)
            if v <= cur:
                L, ph, cur = L2, ph2, v
            if it % 50 == 49: s *= 0.5
        tried += 1
        fine, arg = mu(L, ph, nb=1001)
        if fine < best[0]:
            best = (fine, (L, ph, arg))
            print("pattern %d: mu=%.5f at b=%.4f  %s phase=%.4f" % (tried, fine, arg, L, ph), flush=True)
    print("patterns", tried, "best", best[0])

main()
