"""Which views (colour, {C-1, C1} unordered, C0) occur in the reachable states of Algorithm 1 (f = 1,
the strong crash adversary) on rings n = 4..16, and which views occur on n = 3 but never on
n >= 4 (those could be re-assigned to fix n = 3 without changing anything on n >= 4)."""
import alg1
def views_of(n, start):
    seen = {start}; stack = [start]; vs = set()
    while stack:
        s = stack.pop()
        pos, col, cr = s
        for i in range(3):
            if cr == i: continue
            cs = lambda p: frozenset(col[j] for j in range(3) if pos[j] == p % n)
            Cm, C0, Cp = cs(pos[i] - 1), cs(pos[i]), cs(pos[i] + 1)
            vs.add((col[i], frozenset([Cm, Cp]), C0))
        for t in alg1.succ(n, s):
            if t not in seen: seen.add(t); stack.append(t)
    return vs
std = ((0, 0, 1), (alg1.F(0), alg1.S1, alg1.Bc(0)), None)
big = set()
for n in range(4, 17): big |= views_of(n, std)
print("views on n>=4 (std start):", len(big))
import itertools, small
allstarts = [(p, c, None) for p in itertools.product(range(3), repeat=3) for c in itertools.product(small.cols, repeat=3)]
best = None
for st in allstarts:
    v3 = views_of(3, st)
    free = v3 - big
    if best is None or len(free) > len(best[1]): best = (st, free)
print("most free views among n=3 starts:", len(best[1]), best[0])
for v in sorted(best[1], key=str)[:12]: print("  ", v)
