"""Find, for a meeting configuration on the line, a crash schedule in which a correct robot walks
more than W nodes away from the meeting window, and print it (referee check of report Sec. 5.2)."""
import sys, itertools
from refline import actions, show
def find(pos, col, budget, lo, hi, W=4, maxd=40):
    lab = 'bbbbb'[:0]
    k = len(pos)
    def rec(pos, col, alive, budget, path, d):
        acts = actions(pos, col)
        en = [i for i in range(k) if alive[i] and acts[i]]
        if not en or d > maxd: return None
        for i in range(k):
            if alive[i] and (pos[i] < lo - W or pos[i] > hi + W): return path + [(pos, col, alive, None)]
        alv = [i for i in range(k) if alive[i]]
        for m in range(0, budget + 1):
            for S in itertools.combinations(alv, m):
                for ph in itertools.product('ab', repeat=m):
                    ch = dict(zip(S, ph))
                    np_, nc_ = list(pos), list(col); na = list(alive)
                    for i in range(k):
                        if not alive[i]: continue
                        if i in ch: na[i] = False
                        if not acts[i] or ch.get(i) == 'a': continue
                        c, dl = next(iter(acts[i]))
                        nc_[i] = c
                        if ch.get(i) != 'b': np_[i] += dl
                    r = rec(tuple(np_), tuple(nc_), tuple(na), budget - m, path + [(pos, col, alive, ch)], d + 1)
                    if r: return r
        return None
    return rec(tuple(pos), tuple(col), (True,) * k, budget, [], 0)

cases = {
 # B intact in P0 (tower {0,1} at -1, front 2 at 0), A intact pair arriving (leader 2 at 2, follower 0 at 3), d=2
 'B-P0 intact, A intact, d=2': ([-1, -1, 0, 2, 3], [0, 1, 2, 2, 0]),
}
for name, (pos, col) in cases.items():
    r = find(pos, col, 2, -1, 3)
    print(name)
    if r is None: print('  no wander'); continue
    for (p, c, a, ch) in r:
        print('  ', show(p, c, a, -8, 12, 'bmfLF'), '  crash:', ch)
