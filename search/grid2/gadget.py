"""Search for the column-0 gadget of the 2-colour algorithm.

The main phase (main2.py) sweeps columns 1..n-1.  Column 0 is swept first by the pair (leader K, follower W)
below a K robot parked at the NW corner; when the leader comes back to (1,0) it sees K ahead and W behind (a
view not used by the main phase).  From  C0 = {K(0,0), K(1,0), W(2,0)}  we search, by DFS over the actions of
views NOT used by the main phase (main views keep their main2 actions), a short sequence of FSYNC rounds that
reaches a configuration of the main phase in column 1.

usage: python gadget.py depth"""
import sys
from model import actions, view_of, occ, DIRS
from main2 import rule, Table, W, K
from col0 import main_views

C = 2; M, N = 12, 12
fixed = main_views()
TARGETS = set()
TARGETS.add(((0, 0, W), (0, 1, W), (1, 1, K)))                    # descent start, column 1
for r in range(1, 6):
    TARGETS.add(tuple(sorted([(0, 0, K), (r, 1, W), (r + 1, 1, K)])))   # descending column 1
    TARGETS.add(tuple(sorted([(0, 0, K), (r, 1, K), (r + 1, 1, W)])))   # ascending column 1
TARGETS.add(tuple(sorted([(0, 0, W), (0, 1, W), (0, 1, K)])))     # split configuration
C0 = ((0, 0, K), (1, 0, K), (2, 0, W))

def views(conf):
    Mo = occ(conf, C)
    return [(view_of(Mo, r, c, k, M, N, C)) for r, c, k in conf]

def apply(conf, vf, acts):
    out = []
    for (r, c, k), (v, fr), (nk, d) in zip(conf, vf, acts):
        if d == 0: out.append((r, c, nk)); continue
        w = fr[0][d - 1]
        out.append((r + DIRS[w + 1][0], c + DIRS[w + 1][1], nk))
    return tuple(sorted(out))

sols = []
def dfs(conf, free, depth, seen):
    if conf in TARGETS:
        sols.append(dict(free)); print('FOUND', conf, free, flush=True); return
    if depth == 0: return
    vf = views(conf)
    # robots whose view is free and unassigned -> branch
    for i, (v, fr) in enumerate(vf):
        if v not in fixed and v not in free:
            for a in actions(v, C):
                free[v] = a
                dfs(conf, free, depth, seen)
                del free[v]
            return
    acts = [fixed[v] if v in fixed else free[v] for v, fr in vf]
    nc = apply(conf, vf, acts)
    if any(not (0 <= r < 6 and 0 <= c < 4) for r, c, _ in nc): return
    if nc in seen or nc == conf: return
    dfs(nc, free, depth - 1, seen | {nc})

if __name__ == '__main__':
    D = int(sys.argv[1])
    start = C0 if len(sys.argv) < 3 else eval(sys.argv[2])
    dfs(start, {}, D, {start})
    print('solutions', len(sols))
