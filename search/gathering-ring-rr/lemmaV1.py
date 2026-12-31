# Does the biggest hole grow within every epoch of task T1 (the source's Lemma V.1)?
# For every reachable state (configuration, phase) in task T1, explore every adversary choice for
# k rounds; report a run that stays in T1 for k rounds with the biggest hole not bigger.
import itertools, sys
from gring import task, moves, unsolvable
def M(occ, n):
    _, holes, _ = task(occ, n)
    return max([l for _, l in holes], default=0)
def check(n, k):
    bad = 0; example = None; seen_start = set()
    for pos in itertools.combinations_with_replacement(range(n), k):
        cnt = [pos.count(x) for x in range(n)]
        key = min(tuple(cnt[(r + s * i) % n] for i in range(n)) for r in range(n) for s in (1, -1))
        if key in seen_start or unsolvable(cnt, n, k): continue
        seen_start.add(key)
        for perm in itertools.permutations(range(k)):
            st = [(tuple(pos), 0)]; seen = set(st)
            while st:
                conf, ph = st.pop(); occ = frozenset(conf)
                if len(occ) == 1: continue
                if task(occ, n)[0] == 1:
                    m0 = M(occ, n)
                    # all runs of k rounds
                    frontier = [(conf, ph)]
                    for _ in range(k):
                        nf = []
                        for c, p in frontier:
                            o = frozenset(c)
                            if task(o, n)[0] != 1 or M(o, n) > m0: continue
                            j = perm[p]
                            for y in moves(o, n, c[j]):
                                c2 = list(c); c2[j] = y; nf.append((tuple(c2), (p + 1) % k))
                        frontier = nf
                    for c, p in frontier:
                        o = frozenset(c)
                        if task(o, n)[0] == 1 and M(o, n) <= m0:
                            bad += 1
                            if example is None: example = (conf, ph, perm, c)
                j = perm[ph]
                for y in moves(occ, n, conf[j]):
                    c2 = list(conf); c2[j] = y; s2 = (tuple(c2), (ph + 1) % k)
                    if s2 not in seen: seen.add(s2); st.append(s2)
    return bad, example
for n, k in ((6, 3), (6, 4), (7, 3), (7, 4), (8, 3), (8, 4), (9, 4), (10, 4), (7, 5), (8, 5)):
    print(n, k, *check(n, k))
