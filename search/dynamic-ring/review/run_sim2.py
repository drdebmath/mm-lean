import sys, random, time, collections
sys.path.insert(0, '.')
import lwr_sim as L
seed = int(sys.argv[1]); budget = float(sys.argv[2])
rng = random.Random(seed)
errs = 0; worst = {}; whys = collections.Counter(); runs = 0; t0 = time.time()
while time.time() - t0 < budget:
    n = rng.randint(3, 30)
    k = rng.randrange(6)
    if k == 0: adv = L.Keeper(rng, eps=rng.choice([0, 0.01, 0.05, 0.2]), seekcatch=rng.random() < 0.2)
    elif k == 1: adv = L.PinUntil(rng.randrange(4))
    elif k == 2: adv = L.Mixed(rng.choice([1, 5, 30, 300]), rng)
    elif k == 3: adv = L.Greedy(wL=rng.choice([0, 50]), noise=rng.choice([0.1, 1, 30]))
    elif k == 4: adv = L.PinNearL(rng.random())
    else: adv = L.Symmetric()
    pa, pb = rng.randrange(n), rng.randrange(n)
    sig = (1, rng.choice((1, -1)))
    if k == 5 or rng.random() < 0.1:
        pa = rng.randrange(n); pb = (-pa) % n; sig = (1, -1)
    out = L.run(n, (pa, pb), sig, adv, rng=random.Random(rng.random()), term_on_port=rng.random() < 0.5)
    runs += 1
    if 'err' in out:
        errs += 1; print('ERR', n, type(adv).__name__, (pa, pb), sig, out, flush=True)
    else:
        key = n
        if out['t'] / n > worst.get(key, (0,))[0]:
            worst[key] = (out['t'] / n, type(adv).__name__)
        whys[tuple(sorted(out['why']))] += 1
print('runs', runs, 'errors', errs, 'secs', round(time.time() - t0, 1))
print('max t/n:', max(w[0] for w in worst.values()), sorted(((n, round(w[0]), w[1]) for n, w in worst.items())))
print(whys.most_common())
