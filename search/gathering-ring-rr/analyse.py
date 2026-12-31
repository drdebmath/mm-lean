# Structure of tasks T1-T3 of GATHERRING (gring.py's reading), from every start of the amended
# class: per-round task transitions, rounds spent in a task, monotone measures.
import itertools, sys
from gring import task, moves, unsolvable
from collections import defaultdict
def biggest(occ, n):
    t, holes, isl = task(occ, n)
    return max([l for _, l in holes], default=0)
def run(n, k):
    trans = defaultdict(int); stay = defaultdict(int); viol = defaultdict(int)
    seen_start = set()
    for pos in itertools.combinations_with_replacement(range(n), k):
        cnt = [pos.count(x) for x in range(n)]
        key = min(tuple(cnt[(r + s * i) % n] for i in range(n)) for r in range(n) for s in (1, -1))
        if key in seen_start or unsolvable(cnt, n, k): continue
        seen_start.add(key)
        for perm in itertools.permutations(range(k)):
            # explore reachable states; record per-round facts
            st = [(tuple(pos), 0)]; seen = set(st)
            while st:
                conf, ph = st.pop()
                occ = frozenset(conf)
                if len(occ) == 1: continue
                t1 = task(occ, n)[0]; j = perm[ph]
                for y in moves(occ, n, conf[j]):
                    c2 = list(conf); c2[j] = y; occ2 = frozenset(c2)
                    t2 = task(occ2, n)[0]
                    trans[(t1, t2)] += 1
                    if t1 == t2 == 1 and biggest(occ2, n) < biggest(occ, n): viol["T1 biggest hole shrinks"] += 1
                    if t1 == t2 == 3 and len(occ2) < len(occ): viol["T3 occupied shrinks"] += 1
                    if t1 == t2 == 2 and len(occ2) < len(occ): viol["T2 occupied shrinks"] += 1
                    s2 = (tuple(c2), (ph + 1) % k)
                    if s2 not in seen: seen.add(s2); st.append(s2)
    return trans, viol
for n, k in ((6, 3), (6, 4), (7, 3), (7, 4), (8, 3), (8, 4), (9, 4), (10, 4)):
    trans, viol = run(n, k)
    print(n, k, sorted({(a, b) for (a, b) in trans if a != b}), dict(viol))
