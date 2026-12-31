"""Paper Lemma 1 (counting form): for i >= 1, at most ell / 2^(i-1) agents reach level i while
being leaders (ell = number of start nodes)."""
import random, sys
from sim import init_rec, random_graph
from chase import step
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
bad = None; worst = 0
for trial in range(trials):
    n = rng.randint(3, 16)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(2, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    best = [0] * k
    for t in range(3000):
        pos, rec = step(adj, pos, rec, labels)
        for i in range(k):
            if rec[i]['mode'] == 'L': best[i] = max(best[i], rec[i]['lv'])
        if len(set(pos)) == k: break
    for i in range(1, max(best) + 1):
        c = sum(1 for b in best if b >= i)
        worst = max(worst, c * 2 ** (i - 1) / ell)
        if c * 2 ** (i - 1) > ell and bad is None: bad = (trial, i, c, ell, n, k)
print('Lemma 1 counting violation:', bad, 'worst c*2^(i-1)/ell', round(worst, 2))
