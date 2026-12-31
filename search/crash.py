"""Crash-tolerant perpetual exploration (Ooshita et al., OPODIS 2024): three oblivious robots
(one colour), visibility 1, ring of n nodes, FSYNC, at most one crash. A crashed robot stays on its
node forever and looks like a correct one. Same views and decision tables as ring3.py.

For each algorithm and each initial configuration: can the adversary (who picks whether and when
one robot crashes, and the direction of every robot whose view is symmetric) produce an execution in
which some node is occupied only finitely often? A node occupied by the crashed robot counts as
visited forever, which only helps the algorithm."""
import itertools, sys
from ring3 import ALGOS, moves, sccs

def succ(alg, n, state):
    pos, cr = state
    out = []
    for c in ([cr] if cr is not None else [None, 0, 1, 2]):   # crash now (or never)
        opts = [[pos[r]] if r == c else moves(alg, n, pos, r) for r in range(3)]
        for np_ in itertools.product(*opts):
            out.append((tuple(np_), c))
    return out

def adversary_wins(alg, n, start):
    # cheap strategies first: crash robot r at once (r = 0, 1, 2), or never crash; then the full game
    for s0 in [(start, 0), (start, 1), (start, 2)]:
        w = search(alg, n, s0, lambda s: succ(alg, n, s))
        if w: return w
    w = search(alg, n, (start, None), lambda s: [t for t in succ(alg, n, s) if t[1] is None])
    return w or search(alg, n, (start, None), lambda s: succ(alg, n, s))

def search(alg, n, s0, nxt):
    seen = {s0}; st = [s0]; G = {}
    while st:
        s = st.pop(); G[s] = nxt(s)
        for t in G[s]:
            if t not in seen: seen.add(t); st.append(t)
    for x in range(n):
        ns = {s for s in seen if x not in s[0]}
        for comp in sccs(list(ns), lambda s: [t for t in G[s] if t in ns]):
            if len(comp) > 1 or comp[0] in G[comp[0]]:
                return x, comp
    return None

if __name__ == '__main__':
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        starts = sorted({(0,) + tuple(sorted(p)) for p in itertools.product(range(n), repeat=2)})  # rotate robot 0 to node 0
        good = [(i, st) for i, alg in enumerate(ALGOS) for st in starts if adversary_wins(alg, n, st) is None]
        print(f'n={n}: (algorithm, start) pairs that survive every adversary: {len(good)}')
        for g in good[:5]: print('  ', g, ALGOS[g[0]])
