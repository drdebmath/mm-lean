# variant: with a third argument, ALL configurations of side <= 2 (also disconnected ones) are starts
"""Referee's independent re-implementation of the interior game of Lemma B2 (game3c.py), with the adversary's
freedom computed from the stabiliser in D4 of the mover's labelled view (not hard-coded case analysis).
3 labelled robots ('generic colours'), round-robin activation, global controller; the controller names a move
(stay/N/E/S/W) for the robot whose turn it is, the adversary replaces it by its image under any element of the
stabiliser of that robot's view.  Phase 1: controller wins if it can force bounding-box side (max coordinate
after normalisation) > D.  Phase 2: from non-aligned safe states, can the controller force the anchor (min
corner) to Chebyshev distance > R before the configuration becomes aligned, adversary staying safe?
usage: python game_indep.py D R"""
import sys, itertools
D, R = int(sys.argv[1]), int(sys.argv[2]); ALL = len(sys.argv) > 3
V = {0: (0, 0), 1: (-1, 0), 2: (0, 1), 3: (1, 0), 4: (0, -1)}
# D4 as 2x2 integer matrices acting on vectors
D4 = [((1,0),(0,1)), ((0,-1),(1,0)), ((-1,0),(0,-1)), ((0,1),(-1,0)),
      ((1,0),(0,-1)), ((-1,0),(0,1)), ((0,1),(1,0)), ((0,-1),(-1,0))]
def act(g, v): return (g[0][0]*v[0] + g[0][1]*v[1], g[1][0]*v[0] + g[1][1]*v[1])
VI = {v: k for k, v in V.items()}
def stab(ps, i):
    p = ps[i]
    seen = {}
    for j, q in enumerate(ps):
        if j != i:
            dv = (q[0]-p[0], q[1]-p[1])
            if abs(dv[0]) + abs(dv[1]) == 1: seen.setdefault(dv, set()).add(j)
    return [g for g in D4 if all(seen.get(act(g, dv)) == lab for dv, lab in seen.items())]
def norm(ps):
    a = min(p[0] for p in ps); b = min(p[1] for p in ps)
    return tuple((p[0]-a, p[1]-b) for p in ps), (a, b)
def side(s): return max(max(p) for p in s)
def aligned(s): return len({p[0] for p in s}) == 1 or len({p[1] for p in s}) == 1
def conn(s):
    comp = {0}; ch = True
    while ch:
        ch = False
        for j in range(3):
            if j not in comp and any(abs(s[j][0]-s[i][0]) + abs(s[j][1]-s[i][1]) <= 1 for i in comp): comp.add(j); ch = True
    return len(comp) == 3
def choices(s, t):
    """list over controller intents of the list of adversary outcomes: ('X',) or (shape, offset)"""
    G = stab(s, t); res = []
    for d in range(5):
        outs = set()
        for g in G:
            v = act(g, V[d]); q = list(s); q[t] = (q[t][0]+v[0], q[t][1]+v[1])
            n, off = norm(q)
            outs.add(('X',) if side(n) > D else (n, off))
        res.append(list(outs))
    return res
starts = {norm(ps)[0] for ps in itertools.product([(r, c) for r in range(3) for c in range(3)], repeat=3) if (ALL or conn(norm(ps)[0]))}
todo = [(s, t) for s in starts for t in range(3)]; ST = set(todo); CH = {}
while todo:
    s, t = todo.pop(); CH[(s, t)] = c = choices(s, t)
    for outs in c:
        for o in outs:
            if o[0] != 'X' and (o[0], (t+1) % 3) not in ST: ST.add((o[0], (t+1) % 3)); todo.append((o[0], (t+1) % 3))
lose = set()          # states from which the controller forces side > D
while True:
    new = {st for st in ST if st not in lose and any(all(o[0] == 'X' or (o[0], (st[1]+1) % 3) in lose for o in outs) for outs in CH[st])}
    if not new: break
    lose |= new
print('phase 1: D', D, 'states', len(ST), 'controller-wins', len(lose), 'connected starts lost', sum((s, t) in lose for s in starts for t in range(3)))
safe = ST - lose
p2 = set()
for (s, t) in safe:
    if not aligned(s) and s in starts: p2.add((s, t))
    if aligned(s):
        for outs in CH[(s, t)]:
            for o in outs:
                if o[0] != 'X' and not aligned(o[0]) and (o[0], (t+1) % 3) in safe: p2.add((o[0], (t+1) % 3))
NA = [st for st in safe if not aligned(st[0])]
anc = [(a, b) for a in range(-R, R+1) for b in range(-R, R+1)]
W = set()
while True:
    new = set()
    for (s, t) in NA:
        for a in anc:
            if (s, a, t) in W: continue
            for outs in CH[(s, t)]:
                good = True
                for o in outs:
                    if o[0] == 'X' or (o[0], (t+1) % 3) in lose: continue      # adversary never picks these
                    if aligned(o[0]): good = False; break
                    na = (a[0]+o[1][0], a[1]+o[1][1])
                    if max(abs(na[0]), abs(na[1])) > R: continue
                    if (o[0], na, (t+1) % 3) not in W: good = False; break
                if good: new.add((s, a, t)); break
    if not new: break
    W |= new
print('phase 2: starts', len(p2), 'controller forces drift >', R, 'from', sum((s, (0, 0), t) in W for s, t in p2))
