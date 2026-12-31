import sys, random, time, collections
sys.path.insert(0, '.')
import lwr_sim as L

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
ns = [3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 20, 24, 25, 30]
errs = 0; worst = {}; whys = collections.Counter(); runs = 0
t0 = time.time()
def advs(n):
    out = [('rand', L.Random(0.5)), ('rand9', L.Random(0.95)), ('lead', L.Lead()), ('alt', L.Alternate()),
           ('pinL', L.PinNearL()), ('pinL2', L.PinNearL(0.3)), ('greedy', L.Greedy()), ('passX', L.PassBlockX()),
           ('sym', L.Symmetric()), ('mixed', L.Mixed(rng.choice([3, 17, 50, 200]), rng))]
    out += [('pinuntil%d' % k, L.PinUntil(k)) for k in (0, 1, 2)]
    return out
for n in ns:
    for name, adv in advs(n):
        for rep in range(3):
            pa, pb = rng.randrange(n), rng.randrange(n)
            sig = (1, rng.choice((1, -1)))
            if name == 'sym':
                pa = rng.randrange(1, n); pb = (-pa) % n; sig = (1, -1)
            out = L.run(n, (pa, pb), sig, adv, rng=random.Random(rng.random()))
            runs += 1
            if 'err' in out:
                errs += 1; print('ERR', n, name, (pa, pb), sig, out, flush=True)
            else:
                worst[n] = max(worst.get(n, 0), out['t'] / n); whys[tuple(sorted(out['why']))] += 1
print('runs', runs, 'errors', errs, 'secs', round(time.time() - t0, 1))
print({n: round(w, 1) for n, w in worst.items()})
print(whys.most_common())
