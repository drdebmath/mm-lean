"""Sound version of the local lemma (see game3.py for the model).  Leaving the box (spread > D) now counts
as a WIN for the controller, so the result is sound: if the controller cannot win from a start shape, the
adversary has a strategy keeping the spread <= D and the anchor within distance R of its start for as long
as the configuration stays non-aligned (and in the interior).  Start shapes: every CONNECTED non-aligned
configuration (an L of three single robots) and every non-aligned configuration obtained from an aligned
connected configuration by one move.  Phase 1: safety game on shapes (avoid box exit); phase 2: anchor game
restricted to the adversary's safe region.
usage: python game3b.py D R [S0]   (S0: spread bound of the aligned configurations used to make start shapes)"""
import sys
from collections import deque
D = int(sys.argv[1]); R = int(sys.argv[2]); K = 3; ALLALIGNED = True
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
            if aligned(n): outs.append(('a',))
            elif spread(n) > D: outs.append(('x',))
            else: outs.append(('s', n, off))
        opts.append(outs)
    return opts
# start shapes
import itertools
starts = set()
S0 = int(sys.argv[3]) if len(sys.argv) > 3 else 3
cells = [(r, c) for r in range(S0 + 1) for c in range(S0 + 1)]
for ps in itertools.product(cells, repeat=K):
    n, _ = norm(ps)
    if not aligned(n) and connected(n): starts.add(n)
    if aligned(n) and (connected(n) or ALLALIGNED):
        for i in range(K):
            for d in DIRS:
                q = list(n); q[i] = (q[i][0] + d[0], q[i][1] + d[1]); m2, _ = norm(q)
                if not aligned(m2): starts.add(m2)
# reachable states
states = set(); dq = deque()
for s in starts:
    for t in range(K):
        states.add((s, t)); dq.append((s, t))
OPT = {}
while dq:
    s, t = dq.popleft()
    OPT[(s, t)] = options(s, t)
    for opt in OPT[(s, t)]:
        for o in opt:
            if o[0] == 's' and (o[1], (t + 1) % K) not in states:
                states.add((o[1], (t + 1) % K)); dq.append((o[1], (t + 1) % K))
print('start shapes', len(starts), 'reachable states', len(states))
# phase 1: controller attractor of box exit
win = set(); changed = True
while changed:
    changed = False
    for (s, t) in states:
        if (s, t) in win: continue
        for opt in OPT[(s, t)]:
            if all(o[0] == 'x' or (o[0] == 's' and (o[1], (t + 1) % K) in win) for o in opt) and opt and any(o[0] != 'a' for o in opt):
                if all(o[0] != 'a' for o in opt):
                    win.add((s, t)); changed = True; break
safe = states - win
bad_starts = [s for s in starts if any((s, t) in win for t in range(K))]
print('phase 1: states where controller forces box exit', len(win), '; start shapes affected', len(bad_starts))
for s in bad_starts[:5]: print('   ', s)
# phase 2: anchor game on safe states
anchors = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]
W2 = set(); changed = True; it = 0
while changed:
    changed = False; it += 1
    for (s, t) in safe:
        for anc in anchors:
            if (s, anc, t) in W2: continue
            for opt in OPT[(s, t)]:
                ok = True
                for o in opt:
                    if o[0] == 'a': ok = False; break
                    if o[0] == 'x': continue            # cannot happen from safe states if adversary avoids; counts as win
                    na = (anc[0] + o[2][0], anc[1] + o[2][1])
                    if max(abs(na[0]), abs(na[1])) > R: continue
                    nxt = (o[1], (t + 1) % K)
                    if nxt in win: continue             # controller can force box exit from there
                    if (o[1], na, (t + 1) % K) not in W2: ok = False; break
                if ok: W2.add((s, anc, t)); changed = True; break
bad2 = [s for s in starts if any((s, (0, 0), t) in W2 or (s, t) in win for t in range(K))]
print('phase 2 (R=%d): start shapes from which the controller wins' % R, len(bad2), 'iterations', it)
for s in bad2[:5]: print('   ', s)
