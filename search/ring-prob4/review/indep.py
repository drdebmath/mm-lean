"""Referee's independent model of Devismes-Petit-Tixeuil (RR-6838, Algorithms 1-4).

Written from the paper's text, on node occupancy (not on gap vectors), with labelled robots.
A state is a tuple of 4 robot positions (labels fixed), normalised so robot 0 is at node 0.
Phase I only (until a 4-segment); Phase II/III costs are added analytically (2 and n-5).

rules(pos, n, fix) -> None if 4-segment, else dict robot -> (kind, targets)
   kind 'det' (moves when activated) or 'try' (moves with prob 1/2);
   targets = set of neighbouring nodes it may move to (two => adversary picks).
"""
import itertools


def runs(occ, n, val):
    """maximal runs of nodes with occ[x]==val, as lists of nodes (cyclic)."""
    if all(occ[x] == val for x in range(n)):
        return [list(range(n))]
    start = next(x for x in range(n) if occ[x] != val)
    out, cur = [], []
    for k in range(1, n + 1):
        x = (start + k) % n
        if occ[x] == val:
            cur.append(x)
        else:
            if cur:
                out.append(cur)
            cur = []
    return out


def rules(pos, n, fix=False):
    occ = [0] * n
    for p in pos:
        occ[p] += 1
    assert max(occ) == 1, 'tower in Phase I'
    segs = runs(occ, n, 1)
    holes = runs(occ, n, 0)
    if len(segs) == 1:
        return None                       # 4-segment
    # neighbouring holes of a robot at node p: the holes containing p-1 / p+1
    hole_of = {}
    for h in holes:
        for x in h:
            hole_of[x] = tuple(h)
    def nbr_holes(p):                     # list of (hole, first node toward it)
        res = []
        for d in (-1, 1):
            q = (p + d) % n
            if occ[q] == 0:
                res.append((hole_of[q], q))
        return res
    lens = sorted(len(s) for s in segs)
    R = {}
    rob = {p: i for i, p in enumerate(pos)}
    if lens == [1, 3]:
        iso = next(s[0] for s in segs if len(s) == 1)
        nh = nbr_holes(iso)
        m = min(len(h) for h, _ in nh)
        R[rob[iso]] = ('det', {q for h, q in nh if len(h) == m})
        return R
    if lens == [1, 1, 2]:
        seg2 = next(s for s in segs if len(s) == 2)
        ends = set(seg2)
        best = None
        cand = []
        for s in segs:
            if len(s) != 1:
                continue
            p = s[0]
            # hole having me and an extremity of the 2-segment as neighbours
            for h, q in nbr_holes(p):
                other_end = [(h[0] - 1) % n, (h[-1] + 1) % n]
                if any(e in ends for e in other_end):
                    cand.append((len(h), p, q))
        m = min(c[0] for c in cand)
        for d, p, q in cand:
            if d == m:
                R.setdefault(rob[p], ('det', set()))[1].add(q)
        return R
    if lens == [2, 2]:
        m = max(len(h) for h in holes)
        for p in pos:
            for h, q in nbr_holes(p):
                if len(h) == m:
                    R.setdefault(rob[p], ('try', set()))[1].add(q)
        return R
    assert lens == [1, 1, 1, 1]
    m = max(len(h) for h in holes)
    nmax = sum(1 for h in holes if len(h) == m)
    nb = {p: [(h, q) for h, q in nbr_holes(p) if len(h) == m] for p in pos}
    cnt = sum(1 for p in pos if nb[p])
    if cnt == 4:                                         # line 17-18
        for p in pos:
            if fix and nmax == 3 and len(nb[p]) != 2:
                continue
            R[rob[p]] = ('try', {q for h, q in nb[p]})
        return R
    if cnt == 3:                                         # line 20-22
        r0 = next(p for p in pos if not nb[p])
        for p in pos:
            if len(nb[p]) == 1:
                nh = nbr_holes(p)
                # toward r0 through my shortest neighbouring hole
                sh = min(nh, key=lambda t: len(t[0]))
                other_ends = [(sh[0][0] - 1) % n, (sh[0][-1] + 1) % n]
                assert r0 in other_ends and len(sh[0]) < m
                R[rob[p]] = ('det', {sh[1]})
        return R
    assert cnt == 2 and nmax == 1                        # line 24-26
    for p in pos:
        if nb[p]:
            nh = nbr_holes(p)
            sh = min(nh, key=lambda t: len(t[0]))
            assert len(sh[0]) < m
            R[rob[p]] = ('det', {sh[1]})
    return R


def norm(pos, n):
    return tuple((p - pos[0]) % n for p in pos)


def actions(pos, n, fix=False):
    """yield (activated set, list of (prob, moves, newpos)) for every adversary choice:
    a non-empty set of enabled robots and a target for each robot with two targets."""
    R = rules(pos, n, fix)
    en = sorted(R)
    for k in range(1, len(en) + 1):
        for S in itertools.combinations(en, k):
            for tg in itertools.product(*[sorted(R[i][1]) for i in S]):
                tries = [i for i in S if R[i][0] == 'try']
                outs = {}
                for coins in itertools.product((0, 1), repeat=len(tries)):
                    win = {i for i, c in zip(tries, coins) if c}
                    movers = [(i, t) for i, t in zip(S, tg)
                              if R[i][0] == 'det' or i in win]
                    new = list(pos)
                    for i, t in movers:
                        new[i] = t
                    assert len(set(new)) == 4, ('tower', pos, S, tg)
                    key = (len(movers), norm(new, n))
                    outs[key] = outs.get(key, 0) + 0.5 ** len(tries)
                yield S, [(p, c, s) for (c, s), p in outs.items()]


def states(n):
    for a in range(1, n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                yield (0, a, b, c)
