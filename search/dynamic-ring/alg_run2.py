import sys, random, time, collections
sys.path.insert(0, '.')
from alg_sim import simulate, RandomAdv, SmartAdv

PROFILES = [dict(w_inf=1000, w_co=100, w_L=50, w_pin=10),
            dict(w_inf=1000, w_co=2000, w_L=50, w_pin=10),
            dict(w_inf=1000, w_co=2000, w_L=500, w_pin=10),
            dict(w_inf=3000, w_co=2000, w_L=500, w_pin=100)]

def main(ns, reps, seed):
    rng = random.Random(seed)
    worst = {}; errors = []; whys = collections.Counter()
    for n in ns:
        for r in range(reps):
            pa = rng.randrange(n); pb = rng.randrange(n)
            if rng.random() < 0.3: pb = (-pa) % n
            sig = (1, rng.choice((1, -1)))
            k = r % (len(PROFILES) + 1)
            adv = RandomAdv(rng.choice((0.3, 0.6, 0.9))) if k == len(PROFILES) else SmartAdv(noise=rng.choice((0.0, 0.3, 1.0)), **PROFILES[k])
            out = simulate(n, (pa, pb), sig, adv, rng=random.Random(rng.randrange(10**9)))
            if 'error' in out:
                errors.append((n, pa, pb, sig, k, out))
            else:
                worst[n] = max(worst.get(n, 0), out['t'])
                whys[tuple(sorted(out['why']))] += 1
    print('worst t/n:', {n: round(worst[n] / n, 1) for n in worst})
    print('errors:', len(errors))
    for e in errors[:8]: print('  ', e)
    for w, c in whys.most_common(): print('  ', c, w)

if __name__ == '__main__':
    t0 = time.time()
    main([int(a) for a in sys.argv[1].split(',')], int(sys.argv[2]), int(sys.argv[3]))
    print('elapsed', round(time.time() - t0, 1))
