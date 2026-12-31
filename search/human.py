"""The adversary of the proof by hand (proof/human-proof.md, formalised in
Theorems/RingObliviousHand.lean), written as code so that every step can be checked against all
432 algorithms and all starting configurations.

The adversary looks at the shape of the configuration, takes a few moves to a "safe"
configuration, then repeats a cycle in which every robot is activated. `check` verifies
that every round is a legal SSYNC round, that the cycle returns to its first configuration
and activates every robot, and counts the nodes ever occupied."""
import itertools, sys
from ring3 import ALGOS, moves

ALL = frozenset({0, 1, 2})

def rd(n, a, b):            # distance on the ring
    d = (a - b) % n
    return min(d, n - d)

def isolated(n, pos):       # shape I: pairwise distance >= 2
    return all(rd(n, pos[i], pos[j]) >= 2 for i, j in itertools.combinations(range(3), 2))

def frozen(alg, n, pos):
    return all(moves(alg, n, pos, r) == [pos[r]] for r in range(3))

def mv(pos, **kw):
    p = list(pos)
    for k, v in kw.items(): p[int(k[1:])] = v
    return tuple(p)

def step(pos, S, new):     # new: dict robot -> destination
    p = list(pos)
    for r, x in new.items(): p[r] = x
    return (frozenset(S), tuple(p))

def shape(n, pos):
    """('I',), ('P',i,j,k), ('T2',i,j,k), ('L',i,m,j), ('T3',), ('T21',i,j,k) — robot names
    i, j, ... as in the proof."""
    c = {}
    for r, x in enumerate(pos): c.setdefault(x, []).append(r)
    nodes = list(c)
    if len(nodes) == 1: return ('T3',)
    if len(nodes) == 2:
        t = [x for x in nodes if len(c[x]) == 2][0]; s = [x for x in nodes if len(c[x]) == 1][0]
        i, j = c[t]; k = c[s][0]
        return ('T21' if rd(n, t, s) == 1 else 'T2', i, j, k)
    if isolated(n, pos): return ('I',)
    for r in range(3):
        o = [q for q in range(3) if q != r]
        if all(rd(n, pos[r], pos[q]) == 1 for q in o):
            return ('L', o[0], r, o[1])
    for i, j in itertools.combinations(range(3), 2):
        if rd(n, pos[i], pos[j]) == 1:
            k = 3 - i - j
            return ('P', i, j, k)
    raise ValueError(pos)

def away(n, pos, k, x):
    """z' of the proof: z - 1 if z = x - 2, else z + 1"""
    z = pos[k]
    return (z - 1) % n if z == (x - 2) % n else (z + 1) % n

def strategy(alg, n, pos):
    """returns (transient steps, cycle steps)"""
    if frozen(alg, n, pos):
        return [], [(ALL, pos)]
    sh = shape(n, pos); A = lambda v: alg[v]
    def then(st):
        S, new = st
        t, c = strategy(alg, n, new)
        return [st] + t, c
    if sh[0] == 'I':        # s1 = M (else frozen): everyone steps the same way, then back
        e = getattr(strategy, 'dir', 1); strategy.dir = 1
        q = tuple((x + e) % n for x in pos)
        return [], [(ALL, q), (ALL, pos)]
    if sh[0] == 'P':
        _, i, j, k = sh
        if (pos[j] - pos[i]) % n != 1: i, j = j, i     # j is on x + 1
        x, y = pos[i], pos[j]
        p, s1 = A((1, 0, 1)), A((1, 0, 0))
        if p == 'S':        # s1 = M: the single bounces away from the pair
            z = away(n, pos, k, x)
            return [], [step(pos, ALL, {k: z}), step(mv(pos, **{f'r{k}': z}), ALL, {k: pos[k]})]
        if p == 'A':        # one robot of the pair steps out: shape I
            if rd(n, pos[k], (x - 2) % n) != 0:
                strategy.dir = 1; return then(step(pos, {i}, {i: (x - 1) % n}))
            strategy.dir = -1; return then(step(pos, {j}, {j: (y + 1) % n}))
        # p == 'B': the pair swaps every round; the single stays or bounces
        sw = {i: y, j: x}
        if s1 == 'S':
            return [], [step(pos, ALL, sw), step(mv(pos, **{f'r{i}': y, f'r{j}': x}), ALL, {i: x, j: y})]
        z = away(n, pos, k, x)
        q = mv(pos, **{f'r{i}': y, f'r{j}': x, f'r{k}': z})
        return [], [step(pos, ALL, {**sw, k: z}), step(q, ALL, {i: x, j: y, k: pos[k]})]
    if sh[0] == 'T2':
        _, i, j, k = sh; x = pos[i]
        d, s1 = A((2, 0, 0)), A((1, 0, 0))
        if d == 'S':        # s1 = M
            z = away(n, pos, k, x)
            return [], [step(pos, ALL, {k: z}), step(mv(pos, **{f'r{k}': z}), ALL, {k: pos[k]})]
        if pos[k] == (x + 2) % n:       # i leaves the tower away from k: shape P
            return then(step(pos, {i}, {i: (x - 1) % n}))
        return then(step(pos, {j}, {j: (x + 1) % n}))
    if sh[0] == 'L':
        _, i, m, j = sh; x = pos[m]
        p, t = A((1, 0, 1)), A((1, 1, 1))
        out = (2 * pos[j] - x) % n
        if p == 'A': return then(step(pos, {j}, {j: out}))     # shape P
        if p == 'B': return then(step(pos, {i}, {i: x}))       # shape T21
        return then(step(pos, {m}, {m: pos[i]}))              # p = S, t = M: shape T2
    if sh[0] == 'T3':       # tr = M
        x = pos[0]
        return then(step(pos, {0}, {0: (x + 1) % n}))         # shape T21
    if sh[0] == 'T21':
        _, i, j, k = sh; x, s = pos[i], pos[k]
        u, q, tr = A((2, 0, 1)), A((1, 0, 2)), A((3, 0, 0))
        back = (2 * x - s) % n
        if u == 'A': return then(step(pos, {i, j}, {i: back, j: back}))   # shape T2
        if q == 'A': return then(step(pos, {k}, {k: (2 * s - x) % n}))     # shape T2
        if u == 'S':        # q = B: k joins, T3; then each robot steps out and back
            p3 = mv(pos, **{f'r{k}': x})
            cyc = []
            for r in range(3):
                cyc += [step(p3, {r}, {r: s}), step(mv(p3, **{f'r{r}': s}), {r}, {r: x})]
            if tr == 'S': return [step(pos, {k}, {k: x})], [(ALL, p3)]
            return [step(pos, {k}, {k: x})], cyc
        if q == 'S':        # u = B
            cyc = []
            for r in (i, j):
                cyc += [step(pos, {r}, {r: s}), step(mv(pos, **{f'r{r}': s}), {r}, {r: x})]
            return [], cyc + [(frozenset({k}), pos)]
        # u = B, q = B: everyone, every round
        p1 = mv(pos, **{f'r{i}': s, f'r{j}': s, f'r{k}': x})
        return [], [step(pos, ALL, {i: s, j: s, k: x}), step(p1, ALL, {i: x, j: x, k: s})]
    raise ValueError(sh)

def legal(alg, n, pos, S, new):
    return S and all((new[r] in moves(alg, n, pos, r)) if r in S else new[r] == pos[r] for r in range(3))

def check(alg, n, start):
    tr, cyc = strategy(alg, n, start)
    p = start; seen = set(start)
    for S, new in tr:
        assert legal(alg, n, p, S, new), ('transient', start, p, S, new)
        p = new; seen |= set(p)
    c0 = p; act = set()
    for S, new in cyc:
        assert legal(alg, n, p, S, new), ('cycle', start, p, S, new)
        p = new; seen |= set(p); act |= S
    assert p == c0 and act == {0, 1, 2}, ('not a fair cycle', start, c0, p, act)
    return seen, len(tr)

if __name__ == '__main__':
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        starts = list(itertools.product(range(n), repeat=3))
        worst = 0; maxtr = 0; bad = 0
        for alg in ALGOS:
            for st in starts:
                try:
                    seen, t = check(alg, n, st)
                except (AssertionError, ValueError) as e:
                    bad += 1
                    if bad <= 3: print('  FAIL', n, alg, e)
                    continue
                worst = max(worst, len(seen)); maxtr = max(maxtr, t)
        print(f'n={n}: failures {bad}, most nodes ever occupied {worst}, longest transient {maxtr}')
