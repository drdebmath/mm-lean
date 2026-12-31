import sys, random, collections
sys.path.insert(0, '.')
from alg_sim import simulate, PassBlockXAdv
rng = random.Random(5); errs = 0; worst = {}; whys = collections.Counter()
for n in [4, 5, 6, 8, 10, 13, 16, 24]:
    for r in range(20):
        pa, pb = rng.randrange(n), rng.randrange(n)
        out = simulate(n, (pa, pb), (1, rng.choice((1, -1))), PassBlockXAdv(), rng=random.Random(r))
        if 'error' in out: errs += 1; print(n, pa, pb, out)
        else: worst[n] = max(worst.get(n, 0), out['t']); whys[tuple(sorted(out['why']))] += 1
print('errors', errs, {n: round(worst[n] / n, 1) for n in worst}); print(whys.most_common())
