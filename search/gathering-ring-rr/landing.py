# Where does a run land when it leaves task T1?  Every start of the amended class, every
# round-robin order, every adversary choice; record (task, sorted hole sizes) of the first
# configuration outside T1 reached from a T1 configuration.
import itertools, sys
from gring import task, moves, unsolvable
from collections import Counter
def holes(occ, n):
    t, hs, isl = task(occ, n)
    return tuple(sorted(l for _, l in hs))
def run(n, k, distinct=False):
    land = Counter(); seen_start = set()
    starts = []
    if distinct:
        starts = [tuple(c) for c in itertools.combinations(range(n), k)]
    else:
        for pos in itertools.combinations_with_replacement(range(n), k):
            cnt = [pos.count(x) for x in range(n)]
            key = min(tuple(cnt[(r + s * i) % n] for i in range(n)) for r in range(n) for s in (1, -1))
            if key in seen_start or unsolvable(cnt, n, k): continue
            seen_start.add(key); starts.append(pos)
    for pos in starts:
        for perm in itertools.permutations(range(k)):
            st = [(tuple(pos), 0)]; seen = set(st)
            while st:
                conf, ph = st.pop(); occ = frozenset(conf)
                if len(occ) == 1: continue
                t1 = task(occ, n)[0]; j = perm[ph]
                for y in moves(occ, n, conf[j]):
                    c2 = list(conf); c2[j] = y; o2 = frozenset(c2)
                    t2 = task(o2, n)[0]
                    if t1 == 1 and t2 != 1:
                        land[(t2, holes(o2, n), len(o2))] += 1
                    s2 = (tuple(c2), (ph + 1) % k)
                    if s2 not in seen: seen.add(s2); st.append(s2)
    return land
args = [(5,3),(5,4),(5,5),(6,3),(6,4),(6,5),(7,3),(7,4),(7,5),(8,3),(8,4),(8,5),(9,4),(10,4),(11,4),(12,4)]
for n, k in args:
    l = run(n, k)
    print(n, k, sorted(l))
for n in (6,7,8,9):
    print(n, "full", sorted(run(n, n, True)))
