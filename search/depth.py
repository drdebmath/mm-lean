"""Check the adversary of the general-f argument (f = 1 here): crash one robot at time 0, take the
longest initially empty arc I, and send every correct robot whose view is symmetric towards the
nearer end of I (outside I: away from I). FSYNC makes the execution deterministic; report the
deepest any robot ever gets into I."""
import itertools, sys
from ring3 import ALGOS

def run(alg, n, start, crash):
    occ = sorted(set(start))
    # longest empty arc: between consecutive occupied nodes (cyclically)
    best = None
    for a, b in zip(occ, occ[1:] + [occ[0] + n]):
        L = b - a - 1
        if best is None or L > best[0]: best = (L, a)
    L, a = best                      # I = a+1 .. a+L (mod n)
    def depth(x):
        k = (x - a) % n              # 1..L inside I
        return min(k, L + 1 - k) if 1 <= k <= L else 0
    def toward_shallow(x):
        k = (x - a) % n
        if 1 <= k <= L: return -1 if k <= (L + 1) / 2 else 1
        return -1 if (x - a) % n > n // 2 else 1    # outside: away from I's near end (any fixed rule)
    pos = list(start); seen = {}; t = 0; deepest = 0
    while tuple(pos) not in seen:
        seen[tuple(pos)] = t; t += 1
        cnt = lambda y: sum(1 for p in pos if p == y % n)
        new = list(pos)
        for r in range(3):
            if r == crash: continue
            x = pos[r]; o, l, rt = cnt(x), cnt(x - 1), cnt(x + 1)
            d = alg[(o, min(l, rt), max(l, rt))]
            if d == 'S': continue
            if l == rt: new[r] = (x + toward_shallow(x)) % n
            elif d == 'A': new[r] = (x - 1) % n if l < rt else (x + 1) % n
            else: new[r] = (x - 1) % n if l > rt else (x + 1) % n
        pos = new
        deepest = max(deepest, max(depth(p) for p in pos))
    return deepest, L

n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
worst = 0; ex = None
for i, alg in enumerate(ALGOS):
    for p in itertools.product(range(n), repeat=2):
        st = (0,) + p
        for c in range(3):
            d, L = run(alg, n, st, c)
            if L >= 12 and d > worst: worst, ex = d, (i, st, c, L)
print('n =', n, ': deepest penetration into the longest empty arc (arcs of length >= 12):', worst, 'example', ex)
