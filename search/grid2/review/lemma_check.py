"""Referee's independent re-check of the local lemmas of Theorem 1 (proof/grid-two-robots.md, Lemmas 1-3).
Does not import the author's code.

L1  With two robots a view has at most one occupied neighbour, so its stabiliser in D4 depends only on the
    pattern (wall / empty / occupied) of the 4 neighbours, NOT on colours or multiplicities.  We enumerate
    the patterns abstractly (labels 'X' wall, '.' empty, 'O' occupied) for every placement on several grids,
    so the check covers every number k of colours at once, and towers (the other robot on the same node).
L2  Freeze: for p1, p2 off the boundary with |p1-p2| >= 2 there are e1, e2 with p_i + e_i off the boundary and
    all four cross distances >= 2; failures only at an inner corner with the other robot diagonal.
L3  Lone robot: explicit trap = a 2 x 2 block of nodes containing p (chosen by rule below), closed under the
    one-robot game, so the adversary keeps the robot within distance 2 (<= 3 claimed) of p forever.
"""
import itertools
DV = [(-1, 0), (0, 1), (1, 0), (0, -1)]
SYMS = [tuple((i + k) % 4 for i in range(4)) for k in range(4)] + \
       [tuple((k - i) % 4 for i in range(4)) for k in range(4)]

def inside(p, m, n): return 0 <= p[0] < m and 0 <= p[1] < n
def add(p, d): return (p[0] + DV[d][0], p[1] + DV[d][1])
def onb(p, m, n): return p[0] in (0, m - 1) or p[1] in (0, n - 1)

def pattern(p, q, m, n):
    out = []
    for d in range(4):
        x = add(p, d)
        out.append('X' if not inside(x, m, n) else ('O' if x == q else '.'))
    return out

def det_dirs(pat):
    """world directions (0..3) fixed by the stabiliser, plus 'stay'; and the orbits of the others"""
    stab = [g for g in SYMS if all(pat[g[i]] == pat[i] for i in range(4))]
    # g acts on world directions; a direction d is deterministic iff g(d) = d for all g in stab
    det = {'stay'} | {d for d in range(4) if pat[d] != 'X' and all(g[d] == d for g in stab)}
    orbits = {frozenset(g[d] for g in stab) for d in range(4) if pat[d] != 'X'}
    return det, orbits

def lemma1_expected(p, q, m, n):
    walls = [d for d in range(4) if not inside(add(p, d), m, n)]
    adj = [d for d in range(4) if add(p, d) == q]
    valid = {d for d in range(4) if d not in walls}
    if not walls:
        return {'stay', adj[0], (adj[0] + 2) % 4} if adj else {'stay'}
    if len(walls) == 1:
        w = walls[0]
        if adj and adj[0] % 2 != w % 2:
            return {'stay'} | valid
        return {'stay', (w + 2) % 4}
    return ({'stay'} | valid) if adj else {'stay'}

def check_L1():
    cnt = bad = 0
    for m, n in [(5, 5), (6, 9), (4, 4), (7, 5), (12, 13)]:
        cells = [(r, c) for r in range(m) for c in range(n)]
        for p in cells:
            for q in cells:                       # q == p is a tower
                det, orbits = det_dirs(pattern(p, q, m, n))
                cnt += 1
                if det != lemma1_expected(p, q, m, n):
                    bad += 1
                # lone interior robot: the move orbit is all 4 directions
                if not onb(p, m, n) and abs(p[0] - q[0]) + abs(p[1] - q[1]) != 1:
                    assert orbits == {frozenset(range(4))}
    print('L1 (colour-free): placements', cnt, 'mismatches', bad)

def check_L2(maxs=14):
    cnt = bad = exc = 0
    for m in range(5, maxs + 1):
        for n in range(5, maxs + 1):
            inner = [(r, c) for r in range(1, m - 1) for c in range(1, n - 1)]
            ok_node = lambda x: 1 <= x[0] <= m - 2 and 1 <= x[1] <= n - 2
            d1 = lambda a, b: abs(a[0] - b[0]) + abs(a[1] - b[1])
            for p1 in inner:
                for p2 in inner:
                    if p1 >= p2 or d1(p1, p2) < 2:
                        continue
                    cnt += 1
                    good = any(ok_node(add(p1, e1)) and ok_node(add(p2, e2)) and
                               min(d1(a, b) for a in (p1, add(p1, e1)) for b in (p2, add(p2, e2))) >= 2
                               for e1 in range(4) for e2 in range(4))
                    if not good:
                        ic = lambda x: x[0] in (1, m - 2) and x[1] in (1, n - 2)
                        if (ic(p1) or ic(p2)) and abs(p1[0] - p2[0]) == 1 and abs(p1[1] - p2[1]) == 1:
                            exc += 1
                        else:
                            bad += 1
    print('L2: pairs', cnt, 'inner-corner diagonal exceptions', exc, 'other failures', bad)

def lone_options(x, m, n):
    """possible orbits of a lone robot's move at x (each orbit = set of reachable nodes); staying is free"""
    walls = [d for d in range(4) if not inside(add(x, d), m, n)]
    nb = {d: add(x, d) for d in range(4) if d not in walls}
    if not walls:
        return [set(nb.values())]
    if len(walls) == 1:
        w = walls[0]
        return [{nb[(w + 2) % 4]}, {nb[d] for d in nb if d % 2 != w % 2}]
    return [set(nb.values())]                      # corner: the two neighbours form one orbit

def check_L3(maxs=12):
    cnt = bad = 0
    for m in range(4, maxs + 1):
        for n in range(4, maxs + 1):
            for p in itertools.product(range(m), range(n)):
                cnt += 1
                # trap: the 2x2 block {r0,r0+1} x {c0,c0+1} containing p, extending towards the interior
                r0 = p[0] if p[0] + 1 < m else p[0] - 1
                c0 = p[1] if p[1] + 1 < n else p[1] - 1
                T = {(r0 + a, c0 + b) for a in (0, 1) for b in (0, 1)}
                closed = all(o & T for x in T for o in lone_options(x, m, n))
                if not closed or p not in T:
                    bad += 1
    print('L3: starts', cnt, 'failures of the explicit 2x2 trap', bad)

if __name__ == '__main__':
    check_L1(); check_L2(); check_L3()
