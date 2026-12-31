"""Check the three steps of the argument on the real views (egocentric, phi = 2, one colour):
random rule tables (a random action for every view, drawn when the view first occurs) for two
robots from random designated starts on the 20 x 20 grid, against the adversary of the proof:
  * pair (both deep, in sight or on one node): frames 0 and 2 quarter turns -> check the two views
    are EQUAL and the sum of the positions is kept;
  * a deep robot not in sight of its partner: check its view is the SAME in all four frames, and
    send a step to the trap partner (same row, column xor 1);
  * otherwise frame 0.
Every round is checked against the step relation of the Lean proof; the core (rows and columns
7..12, 36 nodes) visits are counted."""
import random, sys
A = B = 20
CELLS = [(dr, dc) for dr in range(-2, 3) for dc in range(-2, 3) if abs(dr) + abs(dc) <= 2]
U = [(0, 1), (0, -1), (1, 0), (-1, 0)]
def rot(v, k):
    r, c = v
    for _ in range(k): r, c = -c, r        # qRot (x, y) -> (-y, x)
    return (r, c)
def inv(v, k): return rot(v, (4 - k) % 4)
def ing(p): return 0 <= p[0] < A and 0 <= p[1] < B
def deep(p): return 2 <= p[0] <= 17 and 2 <= p[1] <= 17
def near(p, q): return abs(p[0] - q[0]) + abs(p[1] - q[1]) <= 2
def tr(p): return (p[0], p[1] ^ 1)
def view(pos, i, k):
    """the view of robot i in the frame of k quarter turns: local offset -> None (outside) or count"""
    out = []
    for d in CELLS:
        g = inv(d, k); q = (pos[i][0] + g[0], pos[i][1] + g[1])
        out.append(None if not ing(q) else sum(1 for x in pos if x == q))
    return tuple(out)
def run(seed, rounds=3000):
    rng = random.Random(seed)
    table = {}
    def act(v):
        if v not in table: table[v] = rng.choice([None] + U + [(2, 0)])   # stay, unit steps, a non-unit step
        return table[v]
    pos = [(rng.randrange(A), rng.randrange(B)) for _ in range(2)]
    if rng.random() < 0.3: pos[1] = pos[0]
    core_vis = set(); bad = []
    for t in range(rounds):
        for x in pos:
            if 7 <= x[0] <= 12 and 7 <= x[1] <= 12: core_vis.add(x)
        P, Q = pos
        new = list(pos)
        if deep(P) and deep(Q) and near(P, Q):
            v0, v1 = view(pos, 0, 0), view(pos, 1, 2)
            if v0 != v1: bad.append(("pair views differ", t, pos))
            a = act(v0)
            if a is not None and a in U:
                new = [(P[0] + a[0], P[1] + a[1]), (Q[0] - a[0], Q[1] - a[1])]
            kind = "pair"
        else:
            for i in range(2):
                X, Y = pos[i], pos[1 - i]
                if deep(X) and not near(X, Y):
                    vs = {view(pos, i, k) for k in range(4)}
                    if len(vs) != 1: bad.append(("isolated view depends on frame", t, pos))
                    a = act(view(pos, i, 0))
                    if a is not None and a in U: new[i] = tr(X)
                else:
                    k = 0
                    a = act(view(pos, i, k))
                    if a is not None and a in U:
                        g = inv(a, k); q = (X[0] + g[0], X[1] + g[1])
                        if ing(q): new[i] = q
            kind = "else"
            if deep(P) and deep(Q):
                kind = "both-isolated"
                moved = [new[i] != pos[i] for i in range(2)]
                if moved[0] != moved[1]: bad.append(("isolated robots act differently", t, pos))
        if kind == "pair" and (new[0][0] + new[1][0], new[0][1] + new[1][1]) != (P[0] + Q[0], P[1] + Q[1]):
            bad.append(("pair sum changed", t, pos))
        pos = new
    return len(core_vis), bad
if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    worst = 0; nbad = 0
    for s in range(n):
        cv, bad = run(s)
        worst = max(worst, cv); nbad += len(bad)
        if bad and nbad <= 3: print("BAD", s, bad[:2])
    print("programs:", n, "| violations:", nbad, "| most core nodes visited:", worst, "of 36")
