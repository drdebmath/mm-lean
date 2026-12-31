"""k = 1 sanity checks and exhaustive search over all randomized 2-robot algorithms."""
import itertools, sys, time
from mdp import check

def k1():
    for n in range(3, 9):
        print('k=1 n=%d  M2 move:' % n, check(n, 1, lambda key, sym: ('M',))[0],
              ' M1 random edge:', check(n, 1, lambda key, sym: ('R',))[0],
              ' M1 lazy random:', check(n, 1, lambda key, sym: ('S', 'R'))[0])

def k2(n, sched, model):
    # views of 2 robots: key determined by m = cw distance in canonical reading
    from mdp import view
    keys = {}
    for b in range(1, n):
        key, sym, sign = view((0, b), 0, n)
        keys[key] = sym
    keys = sorted(keys.items())
    opts = []
    for key, sym in keys:
        if sym:
            base = ['S', 'M'] if model == 'M2' else ['S', 'R', 'M']
        else:
            base = ['S', '+', '-']
        subs = [frozenset(s) for r in range(1, len(base)+1) for s in itertools.combinations(base, r)]
        opts.append(subs)
    total = 0; good = []
    for combo in itertools.product(*opts):
        rule = dict(zip([k for k, _ in keys], combo))
        st, _ = check(n, 2, lambda key, sym: tuple(rule[key]), sched)
        total += 1
        if st == 'ok': good.append(rule)
    return total, good

if __name__ == '__main__':
    k1()
    for n in range(3, int(sys.argv[1]) + 1):
        for model in (['M2', 'M1'] if n % 2 == 0 else ['M2']):
            t = time.time()
            tot, good = k2(n, 'seq', model)
            print('k=2 n=%d %s seq: %d rules, %d correct  (%.1fs)' % (n, model, tot, len(good), time.time() - t), flush=True)
