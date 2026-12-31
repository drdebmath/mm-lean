"""Re-run the adversarial lone-robot experiment and print the rounds before the first
safety violation."""
import math, random, sys
import shrink_sim as s
import adv_lone

def run_trace(pos, delta, rng, maxr=20000):
    n = len(pos); light = ['O']*n; term = [False]*n; hist = []
    for r in range(maxr):
        if all(term): return 'ok', hist
        S = [i for i in range(n) if not term[i]]
        plans = {i: s.compute(pos, light, i, rng, rng.random() < 0.5) for i in S}
        hist.append((r, list(pos), list(light), plans))
        new = list(pos)
        for i, (a, d, lt) in plans.items():
            light[i] = lt
            if a == 'term': term[i] = True
            elif a == 'move':
                L = math.dist(pos[i], d); lam = 1.0 if L <= delta else delta / L
                new[i] = (pos[i][0]+lam*(d[0]-pos[i][0]), pos[i][1]+lam*(d[1]-pos[i][1]))
        pos = new
        hv = set(s.hull_strict(pos))
        bad = [i for i in range(n) if light[i] == 'V' and i not in hv]
        if bad:
            hist.append((r+1, list(pos), list(light), None)); return ('BAD', bad), hist
    return 'timeout', hist

rng = random.Random(3)
for trial in range(12):
    n = rng.choice([5, 7, 9]); pos0 = s.gen('symcentre', n, rng)
    for delta in [0.05, 0.01]:
        for act in ['all', 'random']:
            if act != 'all':
                s.run(pos0, delta, 'early', rng, maxr=20000, act=act); continue
            res, hist = run_trace(pos0, delta, rng)
            if res != 'ok' and res != 'timeout':
                print('initial', pos0, 'delta', delta, res)
                for (r, P, Lt, plans) in hist[-3:]:
                    print('round', r)
                    for i in range(len(P)):
                        print('  ', i, Lt[i], P[i], plans[i][:2] if plans else '')
                sys.exit()
