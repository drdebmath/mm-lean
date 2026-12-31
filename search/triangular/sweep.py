"""Exact simulation of the two-robot sweep on the triangular grid (chirality, phi = 2).

Model of `MobilityMatters/Assemble/GraphRobots.lean` (triModel) and `Graphs/TriangularGrid.lean`:
nodes (c, r), c < a, r < b; axial coordinates (c, r - c // 2); neighbours differ by a unit vector
(+-(1,0), +-(0,1), +-(1,-1)); a robot sees the nodes within graph distance phi = 2, named by their
displacement in its frame (a rotation chosen by the adversary for every robot in every round);
FSYNC.  The program: `TriangularPair.lean` (round 0 fixes the roles; then the pair sweeps the
columns as a vertical domino).  Checks, for every a, b in the range and several random frame
sequences: the run equals the abstract run `nextG`, the configuration at round 1 recurs at round
1 + 2a(b-1), and every node is visited in rounds 1 .. 2a(b-1).
"""
import random
from collections import deque
import sys

def rot(v):
    x, y = v
    return (-y, x + y)

def fwd(t, v):
    for _ in range(t):
        v = rot(v)
    return v

UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]

def hexnorm(v):
    x, y = v
    return (abs(x) + abs(y) + abs(x + y)) // 2

class Grid:
    def __init__(self, a, b):
        self.a, self.b = a, b
        self.nodes = [(c, r) for c in range(a) for r in range(b)]
        self.ax = {n: (n[0], n[1] - n[0] // 2) for n in self.nodes}
        self.of_ax = {v: n for n, v in self.ax.items()}
        self.adj = {n: [self.of_ax[(self.ax[n][0] + u[0], self.ax[n][1] + u[1])]
                        for u in UNITS
                        if (self.ax[n][0] + u[0], self.ax[n][1] + u[1]) in self.of_ax]
                    for n in self.nodes}

    def dist_from(self, p):
        d = {p: 0}
        q = deque([p])
        while q:
            x = q.popleft()
            for y in self.adj[x]:
                if y not in d:
                    d[y] = d[x] + 1
                    q.append(y)
        return d

def view(g, pos, frames, i, phi=2):
    p = pos[i]
    d = g.dist_from(p)
    f = frames[i]
    vis = set()
    col = {}
    for w in g.nodes:
        if d[w] <= phi:
            dv = (g.ax[w][0] - g.ax[p][0], g.ax[w][1] - g.ax[p][1])
            vis.add(fwd(f, dv))
    for j, q in enumerate(pos):
        if d[q] <= phi:
            dv = (g.ax[q][0] - g.ax[p][0], g.ax[q][1] - g.ax[p][1])
            col[fwd(f, dv)] = col.get(fwd(f, dv), 0) + 1
    return vis, col

def frame_for(gvec, d):
    for t in range(6):
        if fwd(t, gvec) == d:
            return t
    return 0

def plan(up, right, EU):
    """global move of the pair and the new mode, from the existence of nodes relative to U"""
    if up:
        if EU((0, 1)): return (0, 1), up, right
        if right:
            if EU((1, 0)): return (1, 0), False, right
            if EU((1, -1)): return (1, -1), False, right
            return None, False, False
        if EU((-1, 1)): return (-1, 1), False, right
        if EU((-1, 0)): return (-1, 0), False, right
        return None, False, True
    if EU((0, -2)): return (0, -1), up, right
    if right:
        if EU((1, -2)): return (1, -1), True, right
        if EU((1, -1)): return (1, 0), True, right
        return None, True, False
    if EU((-1, -1)): return (-1, 0), True, right
    if EU((-1, 0)): return (-1, 1), True, right
    return None, True, True

def compute(state, vis, col):
    # partner: the unit name with a robot
    ds = [u for u in col if hexnorm(u) == 1 and col[u] > 0]
    d = ds[0] if ds else (0, 1)
    if state is None:
        role_upper = (-d[0], -d[1]) in vis
        return (role_upper, True, True), None
    role_upper, up, right = state
    g = (0, -1) if role_upper else (0, 1)
    t = frame_for(g, d)
    off = (0, 0) if role_upper else (0, 1)
    EU = lambda q: fwd(t, (q[0] + off[0], q[1] + off[1])) in vis
    m, up2, right2 = plan(up, right, EU)
    act = None if m is None else fwd(t, m)
    return (role_upper, up2, right2), act

def move(g, p, f, act):
    if act is None:
        return p
    for w in g.adj[p]:
        dv = (g.ax[w][0] - g.ax[p][0], g.ax[w][1] - g.ax[p][1])
        if fwd(f, dv) == act:
            return w
    return p

def run(a, b, rng, rounds):
    g = Grid(a, b)
    pos = [(0, 0), (0, 1)]
    st = [None, None]
    hist = []
    for t in range(rounds):
        hist.append((tuple(pos), tuple(st)))
        frames = [rng.randrange(6) for _ in pos]
        outs = [compute(st[i], *view(g, pos, frames, i)) for i in range(2)]
        pos = [move(g, pos[i], frames[i], outs[i][1]) for i in range(2)]
        st = [outs[i][0] for i in range(2)]
    hist.append((tuple(pos), tuple(st)))
    return g, hist

def abstract(a, b, n):
    """the abstract run nextG: (x, yL, up, right), lower robot at axial (x, yL)"""
    def ex(X, Y):
        return 0 <= X < a and 0 <= Y + X // 2 < b
    G = (0, 0, True, True)
    out = [G]
    for _ in range(n):
        x, y, up, right = G
        EU = lambda q: ex(x + q[0], y + 1 + q[1])
        m, up2, right2 = plan(up, right, EU)
        if m is None:
            G = (x, y, up2, right2)
        else:
            G = (x + m[0], y + m[1], up2, right2)
        out.append(G)
    return out

def main():
    lo, hi = int(sys.argv[1]) if len(sys.argv) > 1 else 3, int(sys.argv[2]) if len(sys.argv) > 2 else 9
    bad = 0
    for a in range(lo, hi + 1):
        for b in range(lo, hi + 1):
            P = 2 * a * (b - 1)
            ab = abstract(a, b, P + 2)
            for seed in range(3):
                rng = random.Random(1000 * a + 10 * b + seed)
                g, hist = run(a, b, rng, P + 2)
                # the run equals the abstract run from round 1
                for n in range(P + 2):
                    x, y, up, right = ab[n]
                    L = g.of_ax[(x, y)]
                    U = g.of_ax[(x, y + 1)]
                    pos, st = hist[n + 1]
                    if {pos[0], pos[1]} != {L, U}:
                        print("mismatch", a, b, seed, n, pos, (L, U)); bad += 1; break
                    for i in range(2):
                        if st[i][1:] != (up, right) or (pos[i] == U) != st[i][0]:
                            print("state mismatch", a, b, seed, n, st, pos); bad += 1; break
                if hist[1] != hist[1 + P]:
                    print("no recurrence", a, b, seed); bad += 1
                seen = {p for (pos, _) in hist[1:1 + P] for p in pos}
                if len(seen) != a * b:
                    print("not covered", a, b, seed, a * b - len(seen)); bad += 1
            # the period is exactly the macro-period of 2a passes of b-1 rounds
            if ab[P] != ab[0]:
                print("abstract no recurrence", a, b); bad += 1
    print("checked a, b in", lo, "..", hi, "bad:", bad)

if __name__ == "__main__":
    main()
