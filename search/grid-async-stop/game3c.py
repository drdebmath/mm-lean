"""Unified local lemma for the 3-robot lower bound (interior: no wall in sight).  Model as in game3.py:
round-robin activation, global controller, generic colours, adversary resolves moves inside the orbit of
the view's symmetry group.
 Phase 1 (safety, ALL configurations incl. aligned ones): states (shape, turn) with spread <= D reachable from
   connected configurations; the controller wins if it can force spread > D.  We check that every CONNECTED
   start is safe for the adversary.
 Phase 2 (drift of non-aligned phases): start = every non-aligned state that is a successor (some adversary
   outcome) of a safe aligned state, or a connected non-aligned state; play stays in safe states, ends when
   the configuration is aligned; the controller wins if it forces the anchor beyond Chebyshev distance R.
usage: python game3c.py D R"""
import sys, itertools
from collections import deque
D = int(sys.argv[1]); R = int(sys.argv[2]); K = 3
DIRS = [(-1, 0), (0, 1), (1, 0), (0, -1)]
def aligned(ps): return len({p[0] for p in ps}) == 1 or len({p[1] for p in ps}) == 1
def norm(ps):
    r0 = min(p[0] for p in ps); c0 = min(p[1] for p in ps)
    return tuple((p[0] - r0, p[1] - c0) for p in ps), (r0, c0)
def spread(n): return max(max(x[0] for x in n), max(x[1] for x in n))
def connected(ps):
    seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(len(ps)):
            if j not in seen and abs(ps[i][0] - ps[j][0]) + abs(ps[i][1] - ps[j][1]) <= 1: seen.add(j); st.append(j)
    return len(seen) == len(ps)
def orbits(ps, i):
    p = ps[i]; others = set(ps[:i] + ps[i + 1:])
    nb = [d for d in range(4) if (p[0] + DIRS[d][0], p[1] + DIRS[d][1]) in others]
    if not nb: return [tuple(range(4))]
    if all(d in (0, 2) for d in nb): return [(1, 3), (0,), (2,)]
    if all(d in (1, 3) for d in nb): return [(0, 2), (1,), (3,)]
    return [(d,) for d in range(4)]
def options(shape, turn):
    opts = [[('s', shape, (0, 0))]]
    for orb in orbits(list(shape), turn):
        outs = []
        for d in orb:
            q = list(shape); q[turn] = (q[turn][0] + DIRS[d][0], q[turn][1] + DIRS[d][1])
            n, off = norm(q)
            outs.append(('x',) if spread(n) > D else ('s', n, off))
        opts.append(outs)
    return opts
conn = set()
for ps in itertools.product([(r, c) for r in range(3) for c in range(3)], repeat=K):
    n, _ = norm(ps)
    if connected(n): conn.add(n)
states = set(); dq = deque(); OPT = {}
for s in conn:
    for t in range(K): states.add((s, t)); dq.append((s, t))
while dq:
    s, t = dq.popleft(); OPT[(s, t)] = options(s, t)
    for opt in OPT[(s, t)]:
        for o in opt:
            if o[0] == 's' and (o[1], (t + 1) % K) not in states:
                states.add((o[1], (t + 1) % K)); dq.append((o[1], (t + 1) % K))
win = set(); changed = True
while changed:
    changed = False
    for st in states:
        if st in win: continue
        s, t = st
        for opt in OPT[st]:
            if all(o[0] == 'x' or (o[1], (t + 1) % K) in win for o in opt):
                win.add(st); changed = True; break
safe = states - win
print('D', D, 'states', len(states), 'controller forces spread > D from', len(win),
      '; connected starts lost:', sum(1 for s in conn for t in range(K) if (s, t) in win))
# phase 2
starts = set()
for (s, t) in safe:
    if not aligned(s):
        if connected(s): starts.add((s, t))
        continue
    for opt in OPT[(s, t)]:
        for o in opt:
            if o[0] == 's' and not aligned(o[1]) and (o[1], (t + 1) % K) in safe: starts.add((o[1], (t + 1) % K))
anchors = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]
NA = [st for st in safe if not aligned(st[0])]
W2 = set(); changed = True
while changed:
    changed = False
    for (s, t) in NA:
        for anc in anchors:
            if (s, anc, t) in W2: continue
            for opt in OPT[(s, t)]:
                ok = True
                for o in opt:
                    if o[0] == 'x': continue
                    nxt = (o[1], (t + 1) % K)
                    if nxt in win: continue
                    if aligned(o[1]): ok = False; break
                    na = (anc[0] + o[2][0], anc[1] + o[2][1])
                    if max(abs(na[0]), abs(na[1])) > R: continue
                    if (o[1], na, nxt[1]) not in W2: ok = False; break
                if ok: W2.add((s, anc, t)); changed = True; break
lost = [st for st in starts if (st[0], (0, 0), st[1]) in W2]
print('phase 2: non-aligned start states', len(starts), '; controller forces drift > %d from' % R, len(lost))
for st in lost[:5]: print('   ', st)
