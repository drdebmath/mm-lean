"""Print one terminal run on a small ring in which a crashed robot's view still matches a rule."""
import itertools, sys
from refline import actions, show
n = int(sys.argv[1]) if len(sys.argv) > 1 else 10
START = ([-2, -1, 0, 1, 2], [2, 0, 0, 2, 1])
seen = set()
def rec(pos, col, alive, b, path):
    st = (pos, col, alive, b)
    if st in seen: return None
    seen.add(st)
    acts = actions(pos, col, n)
    if not any(alive[i] and acts[i] for i in range(5)):
        if any(not alive[i] and acts[i] for i in range(5)): return path + [(pos, col, alive, None)]
        return None
    alv = [i for i in range(5) if alive[i]]
    for m in range(b + 1):
        for S in itertools.combinations(alv, m):
            for ph in itertools.product('ab', repeat=m):
                ch = dict(zip(S, ph)); np_, nc_, na = list(pos), list(col), list(alive)
                for i in alv:
                    if i in ch: na[i] = False
                    if not acts[i] or ch.get(i) == 'a': continue
                    c, d = next(iter(acts[i])); nc_[i] = c
                    if ch.get(i) != 'b': np_[i] = (np_[i] + d) % n
                r = rec(tuple(np_), tuple(nc_), tuple(na), b - m, path + [(pos, col, alive, ch)])
                if r: return r
rr = rec(tuple(p % n for p in START[0]), tuple(START[1]), (True,) * 5, 2, [])
for (p, c, a, ch) in rr: print(show(p, c, a, 0, n - 1, 'LFbmf'), ' crash:', ch)
