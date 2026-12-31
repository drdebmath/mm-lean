# Abstract states of the line phase of Nakai et al.'s Algorithm 4, team 3 (nakai_replay.py).
# Every reachable collinear state of many runs (random schedulers + bounded exhaustive search,
# line / tower / triangle / equilateral starts) is abstracted to:
#   the points (sorted along the line; whether the inner point is the midpoint), and per robot
#   (point index, colour, pending effect), the pending effect being: idle; a move (its target
#   relative to the current points: own / mid / point j / inside / outside); or a held snapshot
#   (the colour it will write and the target role of its move).
# Usage: python3 nakai_line_states.py runs depth
import sys, random
from fractions import Fraction as Fr
from collections import Counter
import nakai_replay as N
import nakai_dfs as D

def line_key(pos):
    pts = sorted(set(pos))
    if len(pts) == 1: return pts, (lambda x: 0)
    a = pts[0]; u = N.sub(pts[-1], a)
    key = lambda x: N.dot(N.sub(x, a), u)
    pts.sort(key=key)
    return pts, key

def role(t, pts, key):
    if t in pts: return 'p%d' % pts.index(t)
    if len(pts) >= 2:
        if t == N.mid(pts[0], pts[-1]): return 'mid'
        if not N.collinear(pts + [t]): return 'off'
        if key(pts[0]) < key(t) < key(pts[-1]): return 'in'
        return 'out'
    return 'x'

def abstract(pos, col, ph):
    if not N.collinear(set(pos)): return None
    pts, key = line_key(pos)
    k = len(pts)
    midflag = (k == 3 and pts[1] == N.mid(pts[0], pts[2]))
    robots = []
    for i in range(len(pos)):
        p = ph[i]
        if p[0] == 'idle': eff = ('idle',)
        elif p[0] == 'moving': eff = ('mv', role(p[1], pts, key))
        else:
            _, own, oc, sn = p
            outs = {N.alg(own, oc, sn, t) for t in (True, False)}
            eff = ('lk', tuple(sorted((c, role(d, pts, key)) for c, d in outs)))
        robots.append((pts.index(pos[i]), col[i], eff))
    return (k, midflag, tuple(sorted(robots)))

def collect(R, depth, seed):
    rng = random.Random(seed)
    seen = Counter()
    F = Fr
    starts = [[(F(0), F(0)), (F(0), F(0)), (F(4), F(0))],
              [(F(0), F(0)), (F(1), F(0)), (F(4), F(0))],
              [(F(0), F(0)), (F(2), F(0)), (F(4), F(0))],
              [(F(0), F(0)), (F(4), F(0)), (F(1), F(3))],
              [(F(0), F(0)), (F(2), F(0)), (F(1), F(3))]]
    for st in starts + N.starts(3, rng, 30):
        for name, sc in N.SCHED.items():
            for rep in range(R):
                s = N.St(st, [N.S]*3)
                for t in range(4000):
                    a = abstract(s.pos, s.col, s.ph)
                    if a: seen[a] += 1
                    if N.quiescent(s): break
                    ev = N.events(s)
                    e = rng.choice(ev) if not sc else sc(s, ev, rng)
                    N.apply(s, e, rng)
    for st in starts:
        st0 = (tuple(st), (N.S,)*3, (('idle',),)*3)
        vis = {}; stack = [(st0, 0)]
        while stack:
            x, dep = stack.pop()
            if vis.get(x, -1) >= depth - dep: continue
            vis[x] = depth - dep
            a = abstract(*x)
            if a: seen[a] += 1
            if dep == depth: continue
            for e, x2 in D.succ(x): stack.append((x2, dep + 1))
    return seen

if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    seen = collect(R, depth, 1)
    print('abstract line states:', len(seen))
    # colour-configuration classes (colours per point, ignoring pending)
    cls = Counter()
    for (k, mf, rb) in seen:
        pts = [frozenset(c for (pi, c, e) in rb if pi == j) for j in range(k)]
        sig = (k, mf, tuple(''.join(sorted(p)) for p in pts))
        cls[sig] += 1
    for sig, c in sorted(cls.items(), key=lambda x: (x[0][0], str(x[0]))): print(sig, c)
