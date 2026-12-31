"""Second-level check for the 441 'wander' meeting cases (referee).
For every escape state found by meet_escape.py:
 (1) verify that the escaping robots are a (follower 0, leader 2) pair moving outward, that every
     other robot is not enabled, and that the pair is at distance >= 2 from all of them;
     then the rest of the ring is empty and visited (all 5 robots are in the window), so the pair
     translates rigidly around the ring (rules 6 and 9 only) and arrives at the other side of
     the window; a crash of a pair robot during the lap freezes the survivor far from everybody;
 (2) place the pair at its arrival position (leader 3 nodes before the nearest static robot on the
     other side, moving towards it) and explore every crash schedule within the remaining budget
     on the line; every run must stop (no correct robot enabled) without a further escape.
Static robots crashed during the lap are covered because crashing a disabled robot is invisible."""
import ast, itertools, collections
from refline import actions, show
from meet_escape import explore
WIN = 4
res = collections.Counter(); seen = set()
for line in open('escapes.txt'):
    cfg, (p, c, a, b) = ast.literal_eval(line)
    k = len(p); acts = actions(p, c)
    hi = max(p)
    movers = [i for i in range(k) if a[i] and acts[i]]
    st = [i for i in range(k) if i not in movers]
    # (1)
    ok1 = (len(movers) == 2)
    if ok1:
        f_, l_ = sorted(movers, key=lambda i: p[i])
        ok1 = (c[f_], c[l_]) == (0, 2) and p[l_] == p[f_] + 1 and p[l_] == hi \
              and acts[f_] == {(0, 1)} and acts[l_] == {(2, 1)} \
              and all(p[f_] - p[j] >= 2 for j in st)
    if not ok1:
        res['shape not a clean outgoing pair'] += 1; print('SHAPE', cfg, p, c, a, b); continue
    lo = min(p[j] for j in st)
    # (2) arrival on the other side: mirror nothing, just place pair at lo-4 (follower), lo-3 (leader) moving +
    q = list(p); q[f_] = lo - 4; q[l_] = lo - 3
    key = (tuple(q), c, a, b)
    if key in seen: res['dup'] += 1; continue
    seen.add(key)
    acts2 = actions(q, c)
    assert acts2[f_] == {(0, 1)} and acts2[l_] == {(2, 1)}
    # explore with a window around the static cluster; gap = empty (already visited) -> DE trick:
    # shift so that min = 0 and use DE = 1 (no gap requirement)
    sh = -(lo - 4); q2 = tuple(x + sh for x in q); DE = max(q2)
    esc, bad = explore(q2, c, a, b, DE, need_gap=False)
    if bad: res['bad'] += 1; print('BAD', key, bad[0][0]); continue
    if esc: res['second escape'] += 1; print('ESC2', key, esc[0]); continue
    res['stops'] += 1
print(res)
