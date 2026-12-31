"""Phase I of Devismes-Petit-Tixeuil (RR-6838, Algorithm 2) as a stochastic game.

Configuration: cyclic gap vector g = (g0,g1,g2,g3); robot r_i sits between gap g_{i-1}
(its 'left' hole, direction -1) and gap g_i (its 'right' hole, direction +1).
Moving right: g_{i-1} += 1, g_i -= 1.  Moving left: g_{i-1} -= 1, g_i += 1.

enabled(g) returns a list of (robot, kind, dirs): kind 'det' (moves when activated) or
'try' (moves with prob 1/2 when activated); dirs = allowed directions (if two, the
adversary picks: symmetric view, or the algorithm leaves the choice open).
Returns None when g is a 4-segment (Phase II starts).
"""
import itertools, os
# FIX=1: in the four-isolated case with exactly three lmax-holes, only the robots that
# neighbour two lmax-holes try to move (repairs the trap (L-1,L,L,L), n = 4L+3).
FIX = int(os.environ.get('FIX', '0'))

def zeros(g): return [i for i in range(4) if g[i] == 0]

def enabled(g):
    z = zeros(g)
    if len(z) == 3:
        return None
    L = lambda i: g[(i - 1) % 4]
    R = lambda i: g[i]
    if len(z) == 2 and (z[1] - z[0]) % 4 in (1, 3):     # 3-segment
        # isolated robot: both its gaps > 0
        iso = [i for i in range(4) if L(i) > 0 and R(i) > 0]
        assert len(iso) == 1
        i = iso[0]
        if L(i) < R(i): return [(i, 'det', (-1,))]
        if R(i) < L(i): return [(i, 'det', (+1,))]
        return [(i, 'det', (-1, +1))]
    if len(z) == 1:                                      # unique 2-segment
        j = z[0]  # gap between r_j and r_{j+1} is 0
        a_rob = (j + 2) % 4   # isolated robot next to r_{j+1}, via gap g_{j+1}
        c_rob = (j + 3) % 4   # isolated robot next to r_j, via gap g_{j+3}
        a = g[(j + 1) % 4]; c = g[(j + 3) % 4]
        out = []
        if a <= c: out.append((a_rob, 'det', (-1,)))   # moves toward r_{j+1}: left
        if c <= a: out.append((c_rob, 'det', (+1,)))   # moves toward r_j: right
        return out
    if len(z) == 2:                                      # two 2-segments
        m = max(g)
        out = []
        for i in range(4):
            if L(i) == m and L(i) > 0: out.append((i, 'try', (-1,)))
            if R(i) == m and R(i) > 0: out.append((i, 'try', (+1,)))
        return out
    # four isolated robots
    m = max(g)
    nb = [(L(i) == m) + (R(i) == m) for i in range(4)]
    cnt = sum(1 for x in nb if x > 0)
    if cnt == 4:
        out = []
        three = sum(1 for h in g if h == m) == 3
        for i in range(4):
            if FIX and three and nb[i] != 2: continue
            d = tuple(d for d, h in ((-1, L(i)), (+1, R(i))) if h == m)
            out.append((i, 'try', d))
        return out
    if cnt == 3:
        r0 = [i for i in range(4) if nb[i] == 0][0]
        out = []
        for i in range(4):
            if nb[i] == 1:
                # move toward r0 through shortest neighbouring hole (the non-max one)
                d = -1 if L(i) < R(i) else +1
                # sanity: that hole has r0 as other end
                other = (i + d) % 4
                assert other == r0, (g, i, r0)
                out.append((i, 'det', (d,)))
        return out
    assert cnt == 2
    out = []
    for i in range(4):
        if nb[i] == 1:
            d = -1 if L(i) < R(i) else +1
            assert (L(i) if d == -1 else R(i)) < m
            out.append((i, 'det', (d,)))
    return out

def apply(g, moves):
    g = list(g)
    for i, d in moves:
        if d == +1: g[(i - 1) % 4] += 1; g[i] -= 1
        else:       g[(i - 1) % 4] -= 1; g[i] += 1
    assert min(g) >= 0, ('tower', g, moves)
    return tuple(g)

def canon(g):
    c = []
    for s in (g, g[::-1]):
        for r in range(4): c.append(tuple(s[r:] + s[:r]))
    return min(c)

def actions(g):
    """All adversary choices: nonempty subset of enabled robots + directions.
    Returns list of distributions: list of (prob, cost, nextstate)."""
    en = enabled(g)
    acts = []
    for r in range(1, len(en) + 1):
        for S in itertools.combinations(en, r):
            for dirs in itertools.product(*[e[2] for e in S]):
                dist = {}
                tries = [k for k, e in enumerate(S) if e[1] == 'try']
                for coins in itertools.product((0, 1), repeat=len(tries)):
                    p = 0.5 ** len(tries)
                    mv = [(S[k][0], dirs[k]) for k in range(len(S))
                          if S[k][1] == 'det' or coins[tries.index(k)]]
                    ng = canon(apply(g, mv)) if mv else canon(g)
                    key = (len(mv), ng)
                    dist[key] = dist.get(key, 0) + p
                acts.append([(p, c, s) for (c, s), p in dist.items()])
    return acts

def states(n):
    out = set()
    for a in range(n - 3):
        for b in range(n - 3 - a):
            for c in range(n - 3 - a - b):
                d = n - 4 - a - b - c
                out.add(canon((a, b, c, d)))
    return sorted(out)
