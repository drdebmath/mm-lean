"""Level invariants.  Q1: for every level i, at least 2^i agents have level >= i (=> lv <= log2 k).
Q2: for every leader of level i >= 1 ... (the paper: at most ell/2^(i-1) leaders reach level i)."""
import random, sys
from sim import init_rec, random_graph
from chase import step
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
bad = None; maxratio = 0
for trial in range(trials):
    n = rng.randint(3, 14)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(2, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    for t in range(3000):
        top = max(r['lv'] for r in rec)
        for i in range(top + 1):
            c = sum(1 for r in rec if r['lv'] >= i)
            if c < 2 ** i and bad is None: bad = (trial, t, i, c)
        pos, rec = step(adj, pos, rec, labels)
        if len(set(pos)) == k: break
print('Q1 violation:', bad)
