import sys, random, time, collections
sys.path.insert(0, '.')
from alg_sim import simulate, RandomAdv, SmartAdv, StaticAdv, PinnerAdv

def main(ns, reps, seed):
    rng = random.Random(seed)
    worst = {}; errors = []; whys = collections.Counter()
    for n in ns:
        for r in range(reps):
            pa = rng.randrange(n); pb = rng.randrange(n)
            if rng.random() < 0.3: pb = (-pa) % n
            sig = (1, rng.choice((1, -1)))
            k = r % 4
            if k == 0: adv = StaticAdv(rng.randrange(n))
            elif k == 1: adv = StaticAdv(rng.randrange(n), period=rng.choice((n, 3 * n, 10 * n)))
            elif k == 2: adv = PinnerAdv()
            else: adv = SmartAdv(noise=0.5, w_inf=3000, w_co=2000, w_L=500, w_pin=100)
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
