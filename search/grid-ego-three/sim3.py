"""[Nagahama2022Grid] §4.2.3 (FSYNC, phi = 2, one colour, k = 3, common chirality): Algorithm 1
with the robot of colour W replaced by two robots of colour G on one node.  All robots have the
one colour; a robot reads a node with one robot as G, with two as W, with three as the tower
{G, W}.  Each robot decides alone (the four rotations of its view, every enabled rule; the
scheduler, and so the frame, may pick any): every combination of the three robots' choices is
followed, so the two robots of the W-tower may split if their choices can differ.  The rules are
R1-R10 of the paper and R11, R12 for the 2 x 2 grid (`search/grid-ego/ext.py`); the starts are
the ones of `ext.start` with W read as two robots.  Checks every grid 1 <= a, b <= 16."""
import sys
sys.path.insert(0, '../grid-ego')
from itertools import product
import nagahama1 as N, ext as E   # ext adds R11, R12 to N.RULES

def cell1(m, n, pos, p):
    if not (0 <= p[0] < m and 0 <= p[1] < n): return 'b'
    k = sum(1 for q in pos if q == p)
    return {0: (), 1: ('G',), 2: ('W',), 3: ('G', 'W')}.get(k, ('X',) * k)

def options1(m, n, pos, i):
    p = pos[i]
    own = cell1(m, n, pos, p)
    out = set()
    for k in range(4):
        for (name, col, g, newc, mv) in N.RULES:
            if own != (col,): continue
            if all(N.matches(g[cc], cell1(m, n, pos, (p[0] + N.rot(cc, k)[0], p[1] + N.rot(cc, k)[1])))
                   for cc in N.CELLS):
                d = N.rot(mv, k)
                out.add((name, (p[0] + d[0], p[1] + d[1])))
    return out

def start3(a, b):
    (pg, _), (pw, _) = E.start(a, b)
    return (pg, pw, pw)

def check(m, n):
    s = start3(m, n)
    stack = [(s, frozenset(s), 0)]
    seen = set(); worst = 0; branch = False; split = False
    while stack:
        pos, vis, t = stack.pop()
        if (pos, vis) in seen: continue
        seen.add((pos, vis))
        opts = [options1(m, n, pos, i) for i in range(3)]
        if all(not o for o in opts):
            if len(vis) < m * n: return ("terminal, not explored", t, pos)
            worst = max(worst, t); continue
        if any(len(o) > 1 for o in opts): branch = True
        if t > 4 * m * n + 20: return ("no termination", t, pos)
        choices = [sorted(o) if o else [(None, pos[i])] for i, o in enumerate(opts)]
        for c in product(*choices):
            new = tuple(x[1] for x in c)
            if any(not (0 <= q[0] < m and 0 <= q[1] < n) for q in new): return ("outside", t, pos)
            # the W-tower: robots 1 and 2 together?  (only a statistic: the check above is the test)
            if new[1] != new[2]: split = True
            stack.append((new, vis | set(new), t + 1))
    return ("ok", worst, branch, split)

if __name__ == "__main__":
    bad = 0; anybranch = False; anysplit = False; worst = {}
    for a in range(1, 17):
        for b in range(1, 17):
            r = check(a, b)
            if r[0] != "ok":
                bad += 1; print("FAIL", a, b, r)
            else:
                anybranch |= r[2]; anysplit |= r[3]; worst[(a, b)] = r[1]
    print("grids 1..16 x 1..16, bad:", bad, "| scheduler choice ever:", anybranch,
          "| W-tower ever split:", anysplit, "| 16x16 rounds:", worst.get((16, 16)))
