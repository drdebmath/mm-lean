"""[Nagahama2022Grid] Algorithm 1 (FSYNC, phi = 2, two colours, k = 2, common chirality), the
rules R1-R10 read off the pictures (page 82 of the IJNC version), simulated on every grid.

Semantics (§2.2-2.4): a robot's view is the diamond of radius 2 around it in one of the four
rotations (the robot does not know north); a rule is enabled if its guard matches some rotation
of the view; the scheduler picks the combination when several match.  Guard cells: 'g' grey (no
robot: empty or outside), 'w' white (an empty node), 'b' black (outside the grid), or the
multiset of colours on the node.  FSYNC: every enabled robot moves.  Terminating exploration:
every node visited, and a terminal configuration (no robot enabled) is reached.
"""
import sys
from itertools import product

CELLS = [(-2,0),(-1,-1),(-1,0),(-1,1),(0,-2),(0,-1),(0,0),(0,1),(0,2),(1,-1),(1,0),(1,1),(2,0)]
G, W = 'G', 'W'
def guard(own, spec):
    d = {c: 'g' for c in CELLS}
    d[(0,0)] = (own,)
    d.update(spec)
    return d
L, R, U, D = (0,-1), (0,1), (-1,0), (1,0)
RULES = [
 ("R1", W, guard(W, {(0,-1):(G,), (0,1):'w'}), W, R),
 ("R2", G, guard(G, {(0,1):(W,), (0,2):'w'}), G, R),
 ("R3", G, guard(G, {(0,-1):'w', (0,1):(W,), (0,2):'b', (1,-1):'w', (1,0):'w', (1,1):'w'}), G, D),
 ("R4", W, guard(W, {(-1,1):'b', (0,-1):'w', (0,1):'b', (0,2):'b', (1,-1):(G,), (1,0):'w', (1,1):'b'}), W, D),
 ("R5", G, guard(G, {(-1,-1):'w', (-1,0):'w', (-1,1):(W,), (0,-1):'w', (0,1):'w', (0,2):'b'}), G, L),
 ("R6", G, guard(G, {(-1,-1):'w', (-1,0):'w', (-1,1):'w', (0,-1):'w', (0,1):'w', (0,2):(W,)}), G, L),
 ("R7", W, guard(W, {(-1,-1):'w', (-1,0):'w', (0,-2):(G,), (0,-1):'w'}), W, L),
 ("R8", G, guard(G, {(-1,-1):'b', (-1,0):'w', (-1,1):'w', (0,-2):'b', (0,-1):'b', (0,1):'w', (0,2):(W,), (1,-1):'b', (1,0):'w', (1,1):'w'}), G, D),
 ("R9", W, guard(W, {(-1,-1):'w', (-1,0):'w', (-1,1):'w', (0,-2):'b', (0,-1):'w', (0,1):'w', (1,-1):(G,), (1,0):'w', (1,1):'w'}), W, D),
 ("R10", G, guard(G, {(-1,-1):'b', (-1,0):'w', (-1,1):'w', (0,-2):'b', (0,-1):'b', (0,1):'w', (0,2):(W,), (1,-1):'b', (1,0):'b', (1,1):'b', (2,0):'b'}), G, R),
]
def rot(v, k):
    r, c = v
    for _ in range(k): r, c = c, -r
    return (r, c)
def cell(m, n, conf, p):
    if not (0 <= p[0] < m and 0 <= p[1] < n): return 'b'
    return tuple(sorted(col for (q, col) in conf if q == p))
def matches(spec, val):
    if spec == 'g': return val == 'b' or val == ()
    if spec == 'w': return val == ()
    if spec == 'b': return val == 'b'
    return val == tuple(sorted(spec))
def options(m, n, conf, i):
    p, col = conf[i]
    out = set()
    for k in range(4):
        for (name, own, g, newc, mv) in RULES:
            if own != col: continue
            if all(matches(g[cc], cell(m, n, conf, (p[0] + rot(cc, k)[0], p[1] + rot(cc, k)[1]))) for cc in CELLS):
                d = rot(mv, k)
                q = (p[0] + d[0], p[1] + d[1])
                out.add((name, newc, q))
    return out
def check(m, n, cap=None):
    start = (((0,0), G), ((0,1), W))
    allnodes = m * n
    # DFS over (conf, visited); a cycle or a dead end with unvisited nodes is a failure
    stack = [(start, frozenset([(0,0),(0,1)]), 0)]
    seen = set(); worst = 0; branching = False
    while stack:
        conf, vis, t = stack.pop()
        if (conf, vis) in seen: continue
        seen.add((conf, vis))
        opts = [options(m, n, conf, i) for i in range(2)]
        if all(len(o) == 0 for o in opts):
            if len(vis) < allnodes:
                return ("terminal, not explored", t, conf, sorted(set((r, c) for r in range(m) for c in range(n)) - vis)[:8])
            worst = max(worst, t); continue
        if any(len(o) > 1 for o in opts): branching = True
        choices = [sorted(o) if o else [(None, conf[i][1], conf[i][0])] for i, o in enumerate(opts)]
        for a, b in product(*choices):
            new = ((a[2], a[1]), (b[2], b[1]))
            for (q, _) in new:
                if not (0 <= q[0] < m and 0 <= q[1] < n): return ("moved outside", t, conf, (a, b))
            if t > 4 * m * n + 20: return ("no termination", t, conf, (a[0], b[0]))
            stack.append((new, vis | {new[0][0], new[1][0]}, t + 1))
    return ("ok", worst, branching)

if __name__ == "__main__":
    lo_m, hi_m, lo_n, hi_n = map(int, sys.argv[1:5])
    bad = 0
    for m in range(lo_m, hi_m + 1):
        for n in range(lo_n, hi_n + 1):
            r = check(m, n)
            if r[0] != "ok":
                bad += 1
                if bad <= 8: print(m, n, r)
    print("grids", (hi_m - lo_m + 1) * (hi_n - lo_n + 1), "bad", bad)
