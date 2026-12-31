import sys, random, time, collections
sys.path.insert(0, '.')
import lwr_sim as L
rng = random.Random(int(sys.argv[1])); budget = float(sys.argv[2])
errs = 0; worst = 0; whys = collections.Counter(); runs = 0; t0 = time.time()
while time.time() - t0 < budget:
    n = rng.randint(3, 30)
    k = rng.randrange(3)
    adv = L.OneMover() if k == 0 else L.Starve(rng.randrange(2), eps=rng.choice([0, 0, 0.01, 0.1]))
    pa, pb = rng.randrange(n), rng.randrange(n)
    if pa == pb and k == 0: continue
    sig = (1, rng.choice((1, -1)))
    out = L.run(n, (pa, pb), sig, adv, rng=random.Random(rng.random()), term_on_port=rng.random() < 0.5)
    runs += 1
    if 'err' in out:
        errs += 1; print('ERR', n, type(adv).__name__, (pa, pb), sig, out, flush=True)
    else:
        if out['t'] / n > worst: worst = out['t'] / n; wn = (n, type(adv).__name__)
        whys[(type(adv).__name__,) + tuple(sorted(out['why']))] += 1
print('runs', runs, 'errors', errs, 'max t/n', round(worst, 1), wn)
for k, v in whys.most_common(): print(v, k)
