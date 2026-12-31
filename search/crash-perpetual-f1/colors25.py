"""[Ooshita2025Colors] Algorithms 1 (6f+3 robots, one colour) and 2 (4f+2 robots, colours F, B) at
f = 1, FSYNC, phi = 1, no orientation; every crash (one robot, any round; the colours never change,
so a crash between Compute and Move is a crash before it) and every choice of direction of every
robot.  Perpetual exploration: every node visited infinitely often by a non-crashed robot.
State: sorted tuple of (node, colour, crashed)."""
import sys, itertools
from collections import defaultdict, Counter
F = 1
def num(C, x): return C.get(x, 0)
def alg1(cr, Cm, C0, Cp):           # one colour 'X'
    out = []
    if num(C0, 'X') >= 3*F + 2:
        js = [j for j, Cj in ((-1, Cm), (1, Cp)) if num(Cj, 'X') >= F + 1]
        if js: return [-j for j in js]
    if num(C0, 'X') <= 3*F + 1:
        js = [j for j, Cj in ((-1, Cm), (1, Cp)) if num(Cj, 'X') >= 3*F + 2]
        if js: return js
    return [0]
def alg2(cr, Cm, C0, Cp):
    if cr == 'F':
        js = [j for j, Cj in ((-1, Cm), (1, Cp)) if num(Cj, 'B') >= F + 1]
        if js: return [-j for j in js]
    if cr == 'B':
        js = [j for j, Cj in ((-1, Cm), (1, Cp)) if num(Cj, 'F') >= F + 1]
        if js: return js
    return [0]
def succ(n, st, alg):
    occ = defaultdict(Counter)
    for (p, c, d) in st: occ[p][c] += 1
    opts = []
    for (p, c, d) in st:
        if d: opts.append([(p, c, d)]); continue
        mv = alg(c, occ[(p - 1) % n], occ[p], occ[(p + 1) % n])
        opts.append(sorted({((p + m) % n, c, d) for m in mv}))
    res = set()
    crashed = any(d for (_, _, d) in st)
    for combo in itertools.product(*opts):
        res.add(tuple(sorted(combo)))
        if not crashed:
            for i, r in enumerate(st):
                c2 = list(combo); c2[i] = (r[0], r[1], True)   # robot i crashes this round
                res.add(tuple(sorted(c2)))
    return res
def check(n, start, alg):
    G = {}; seen = {start}; stack = [start]
    while stack:
        s = stack.pop(); G[s] = succ(n, s, alg)
        for t in G[s]:
            if t not in seen: seen.add(t); stack.append(t)
    for v in range(n):
        sub = {s for s in G if not any(p == v and not d for (p, c, d) in s)}
        indeg = defaultdict(int)
        for s in sub:
            for t in G[s]:
                if t in sub: indeg[t] += 1
        q = [s for s in sub if indeg[s] == 0]; rem = 0
        while q:
            s = q.pop(); rem += 1
            for t in G[s]:
                if t in sub:
                    indeg[t] -= 1
                    if indeg[t] == 0: q.append(t)
        if rem < len(sub): return ("FAIL", v, len(G))
    return ("ok", len(G))
def start1(): return tuple(sorted([(0, 'X', False)] * 6 + [(1, 'X', False)] * 3))
def start2(): return tuple(sorted([(0, 'F', False)] * 3 + [(1, 'B', False)] * 3))
if __name__ == "__main__":
    which = sys.argv[1]; lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for n in range(lo, hi + 1):
        r = check(n, start1() if which == '1' else start2(), alg1 if which == '1' else alg2)
        print(which, n, r, flush=True)
