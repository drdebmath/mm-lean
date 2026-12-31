"""Every ring size n >= 6 for crash.py, with the adversary that crashes one robot at time 0.

* 6 <= n <= 29: exhaustive game on the ring itself.
* n >= 24: the adversary keeps every robot within C = 3 of its start. Two robots then interact
  only if they start at most 2C + 1 = 7 apart, so the confined game depends only on which starting
  distances are at most 7, and every such class occurs on a ring of 30 nodes. A confined lasso
  occupies at most 3 (2C + 1) = 21 < n nodes. So it suffices to check every start at n = 30."""
import itertools, sys
from crash import succ, search, ALGOS
from ring3 import sccs

def confined_win(alg, n, start, r, C):
    d = lambda a, b: min((a - b) % n, (b - a) % n)
    ok = lambda p: all(d(p[k], start[k]) <= C for k in range(3))
    s0 = (start, r); seen = {s0}; st = [s0]; G = {}
    while st:
        s = st.pop(); G[s] = [t for t in succ(alg, n, s) if ok(t[0])]
        for t in G[s]:
            if t not in seen: seen.add(t); st.append(t)
    return any(len(c) > 1 or c[0] in G[c[0]] for c in sccs(list(seen), lambda s: G[s]))

def starts(n):
    return sorted({(0,) + tuple(sorted(p)) for p in itertools.product(range(n), repeat=2)})

if __name__ == '__main__':
    bad = 0
    for n in range(6, 30):
        b = sum(1 for alg in ALGOS for st in starts(n) if not search(alg, n, (st, 0), lambda s, alg=alg, n=n: succ(alg, n, s)))
        print(f'n={n}: pairs not beaten by crashing robot 0 at time 0: {b}'); bad += b
    b = sum(1 for alg in ALGOS for st in starts(30) for r in (0,) if not confined_win(alg, 30, st, r, 3))
    print(f'n=30, confined to distance 3: pairs not beaten: {b}'); bad += b
    print('ALL BEATEN' if bad == 0 else 'SOME SURVIVE')
