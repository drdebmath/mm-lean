"""Like gadget.py, but the gadget must work simultaneously on a wide grid and on a 2-column grid (and the
start must also be consistent on 2-column grids).  usage: python gadget2.py depth"""
import sys
from model import actions, view_of, occ, DIRS
from main2 import W, K
from col0 import main_views
from gadget import TARGETS, C0
C = 2
fixed = main_views()
DIMS = [(12, 12), (12, 2)]
def vws(conf, m, n):
    Mo = occ(conf, C); return [view_of(Mo, r, c, k, m, n, C) for r, c, k in conf]
def apply(conf, vf, acts):
    out = []
    for (r, c, k), (v, fr), (nk, d) in zip(conf, vf, acts):
        if d == 0: out.append((r, c, nk)); continue
        w = fr[0][d - 1]; out.append((r + DIRS[w + 1][0], c + DIRS[w + 1][1], nk))
    return tuple(sorted(out))
sols = []
def dfs(states, free, depth):
    if all(s in TARGETS for s in states):
        sols.append(dict(free)); print('FOUND', free, flush=True); return
    if depth == 0: return
    vfs = [None if s in TARGETS else vws(s, *DIMS[i]) for i, s in enumerate(states)]
    for vf in vfs:
        if vf is None: continue
        for v, fr in vf:
            if v not in fixed and v not in free:
                for a in actions(v, C):
                    free[v] = a; dfs(states, free, depth); del free[v]
                return
    new = []
    for i, (s, vf) in enumerate(zip(states, vfs)):
        if vf is None: new.append(s); continue
        nc = apply(s, vf, [fixed[v] if v in fixed else free[v] for v, fr in vf])
        m, n = DIMS[i]
        if any(not (0 <= r < 6 and 0 <= c < min(n, 4)) for r, c, _ in nc) or nc == s: return
        new.append(nc)
    dfs(new, free, depth - 1)
if __name__ == '__main__':
    dfs([C0, C0], {}, int(sys.argv[1]))
    print('solutions', len(sols))
