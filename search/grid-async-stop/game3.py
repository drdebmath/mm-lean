"""Local lemma for the 3-robot lower bound (interior of the grid, no wall in sight).

Game.  Three robots in the plane Z^2, round-robin activation (robot 0, 1, 2, 0, ...: a fair SSYNC/ASYNC
schedule).  The CONTROLLER chooses, for the active robot, to stay or to move with a direction class; it may
use the WHOLE configuration (over-approximation of a real algorithm, whose robots see only distance 1) and
robots are pairwise distinguishable ('generic colours', the most asymmetric case).  A requested move is
resolved by the ADVERSARY inside its orbit under the symmetry group of the robot's view (geometry of the
occupied neighbour nodes): no occupied neighbour -> D4 (4 choices); occupied neighbours on one axis ->
reflection across that axis (perpendicular moves: 2 choices, axial moves: fixed); otherwise trivial.
Play is restricted to NON-ALIGNED configurations (not all robots on one row or one column) of spread <= D;
reaching an aligned configuration ends the play (phase over), leaving the box ends it too (reported).
The controller WINS if it can force the configuration's anchor (min corner) to distance > R from start.
Output: for each R, the number of start shapes from which the controller wins.
usage: python game3.py D R"""
import sys, itertools
D = int(sys.argv[1]); R = int(sys.argv[2]); K = 3
DIRS = [(-1, 0), (0, 1), (1, 0), (0, -1)]

def aligned(ps): return len({p[0] for p in ps}) == 1 or len({p[1] for p in ps}) == 1
def norm(ps):
    r0 = min(p[0] for p in ps); c0 = min(p[1] for p in ps)
    return tuple((p[0] - r0, p[1] - c0) for p in ps), (r0, c0)
def spread(n): return max(max(x[0] for x in n), max(x[1] for x in n))

def orbits(ps, i):
    p = ps[i]; others = set(ps[:i] + ps[i + 1:])
    nb = [d for d in range(4) if (p[0] + DIRS[d][0], p[1] + DIRS[d][1]) in others]
    if not nb: return [tuple(range(4))]
    if all(d in (0, 2) for d in nb): return [(1, 3), (0,), (2,)]      # vertical axis: E/W swapped
    if all(d in (1, 3) for d in nb): return [(0, 2), (1,), (3,)]
    return [(d,) for d in range(4)]

shapes = set()
cells = [(r, c) for r in range(D + 1) for c in range(D + 1)]
for ps in itertools.product(cells, repeat=K):
    n, _ = norm(ps)
    if not aligned(n) and spread(n) <= D: shapes.add(n)
shapes = sorted(shapes)
# state: (shape, anchor, turn); anchor in [-R, R]^2
def transitions(shape, turn):
    """list of controller options; each option = list of (outcome) where outcome is
    ('shape', newshape, offset) or ('exit', kind)"""
    opts = [[('shape', shape, (0, 0))]]                   # stay
    for orb in orbits(list(shape), turn):
        outs = []
        for d in orb:
            q = list(shape); q[turn] = (q[turn][0] + DIRS[d][0], q[turn][1] + DIRS[d][1])
            n, off = norm(q)
            if aligned(n): outs.append(('exit', 'aligned'))
            elif spread(n) > D: outs.append(('exit', 'box'))
            else: outs.append(('shape', n, off))
        opts.append(outs)
    return opts
T = {(s, t): transitions(s, t) for s in shapes for t in range(K)}
win = set()      # (shape, anchor, turn)
changed = True
anchors = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]
def good(out, anc):
    if out[0] == 'exit': return False
    _, n, off = out
    na = (anc[0] + off[0], anc[1] + off[1])
    if max(abs(na[0]), abs(na[1])) > R: return True
    return None if (n, na) else None
it = 0
while changed:
    changed = False; it += 1
    for s in shapes:
        for t in range(K):
            for anc in anchors:
                if (s, anc, t) in win: continue
                for opt in T[(s, t)]:
                    ok = True
                    for out in opt:
                        if out[0] == 'exit': ok = False; break
                        _, n, off = out
                        na = (anc[0] + off[0], anc[1] + off[1])
                        if max(abs(na[0]), abs(na[1])) > R: continue
                        if (n, na, (t + 1) % K) not in win: ok = False; break
                    if ok:
                        win.add((s, anc, t)); changed = True; break
starts = [s for s in shapes if any((s, (0, 0), t) in win for t in range(K))]
print('D', D, 'R', R, 'shapes', len(shapes), 'iterations', it, 'winning start shapes', len(starts))
for s in starts[:5]: print('  e.g.', s)
