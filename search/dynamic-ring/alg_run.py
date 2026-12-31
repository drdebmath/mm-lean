import sys, random, time
sys.path.insert(0, '.')
from alg_sim import simulate, RandomAdv, SmartAdv

def trials(ns, reps, seed=1):
    rng = random.Random(seed)
    worst = {}
    errors = []
    for n in ns:
        for r in range(reps):
            pa = rng.randrange(n); pb = rng.randrange(n)
            if rng.random() < 0.3:                       # mirror-symmetric start
                pa = rng.randrange(n); pb = (-pa) % n
            sig = (1, rng.choice((1, -1)))
            adv = SmartAdv(noise=rng.choice((0.0, 0.3, 1.0))) if r % 3 else RandomAdv(rng.choice((0.3, 0.6, 0.9)))
            out = simulate(n, (pa, pb), sig, adv, rng=random.Random(rng.randrange(10**9)))
            if 'error' in out:
                errors.append((n, pa, pb, sig, type(adv).__name__, out))
            else:
                worst[n] = max(worst.get(n, 0), out['t'])
    return worst, errors

if __name__ == '__main__':
    t0 = time.time()
    ns = [int(a) for a in sys.argv[1].split(',')]
    reps = int(sys.argv[2])
    w, e = trials(ns, reps)
    print('worst time / n:', {n: round(w[n] / n, 1) for n in w})
    print('errors:', len(e))
    for x in e[:10]:
        print(x)
    print('elapsed', round(time.time() - t0, 1))
