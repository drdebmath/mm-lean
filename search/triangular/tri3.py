"""Three robots, light only, phi = 1, FSYNC, self-inconsistent frames (any of the twelve
symmetries of the hexagon, per robot and per round): a rigid triangle that sweeps the columns.
Non-vacuity witness for the one-robot lower bound of `triangular-fsync-perpetual`.

Roles by colour: A (back) `a`; B (front) `b0` check / `b1` go / `bE1`, `bE2` end; C (marker, in
the next column on the sweep side) `cF` (the column beyond C exists) / `cN`; `ini` at the start.
t = B - A (travel), c = C - A (towards the marker).  Every move is a combination of t and c.
"""
import random, sys
from sweep import Grid, hexnorm

INI, A, B0, B1, BE1, BE2, CF, CN = range(8)

def rot(v): return (-v[1], v[0] + v[1])
def mir(v): return (v[1], v[0])
def fwd(f, v):
    turns, m = f
    if m: v = mir(v)
    for _ in range(turns): v = rot(v)
    return v
def add(*vs): return (sum(v[0] for v in vs), sum(v[1] for v in vs))
def neg(v): return (-v[0], -v[1])

def view(g, pos, cols, f, i):
    """phi = 1: the visible local vectors (nodes at distance <= 1) and the robots in range."""
    p = pos[i]
    vis = {(0, 0)} | {fwd(f, (g.ax[w][0] - g.ax[p][0], g.ax[w][1] - g.ax[p][1])) for w in g.adj[p]}
    rob = []
    for j, q in enumerate(pos):
        dv = (g.ax[q][0] - g.ax[p][0], g.ax[q][1] - g.ax[p][1])
        if hexnorm(dv) <= 1:
            rob.append((fwd(f, dv), cols[j], j == i))
    return vis, rob

def rule(own, vis, rob):
    E = lambda z: z in vis
    others = [(v, c) for (v, c, me) in rob if not me]
    if own == INI:
        # the start: A on the corner (two neighbours), B (four), C (five)
        deg = len(vis) - 1
        return {2: A, 4: B0, 5: CF}.get(deg, INI), (0, 0)
    def find(cs):
        r = [v for (v, c) in others if c in cs]
        return r[0] if len(r) == 1 else None
    me = (0, 0)
    if own == A:
        vB, vC = find({B0, B1, BE1, BE2}), find({CF, CN}); pA = me
    elif own in (B0, B1, BE1, BE2):
        vA, vC = find({A}), find({CF, CN}); pA = vA
    else:
        vA, vB = find({A}), find({B0, B1, BE1, BE2}); pA = vA
    # positions of A, B, C relative to me
    PA = me if own == A else vA
    PB = me if own in (B0, B1, BE1, BE2) else (vB if own != A else vB)
    if own == A: PB = vB
    PC = me if own in (CF, CN) else vC
    if None in (PA, PB, PC): return own, None
    t = add(PB, neg(PA)); c = add(PC, neg(PA))
    colB = own if own in (B0, B1, BE1, BE2) else [cl for (v, cl) in others if cl in (B0, B1, BE1, BE2)][0]
    colC = own if own in (CF, CN) else [cl for (v, cl) in others if cl in (CF, CN)][0]
    role = 'A' if own == A else ('B' if own in (B0, B1, BE1, BE2) else 'C')
    if colB == B0:  # check round
        if role == 'B':
            if E(t): return B1, (0, 0)
            return (BE1 if E(c) else BE2), (0, 0)
        if role == 'C':
            return (CF if (E(c) or E(add(c, neg(t)))) else CN), (0, 0)
        return A, (0, 0)
    if colB == B1:  # go round
        if role == 'B': return B0, t
        if role == 'C': return (CF if (E(c) or E(add(c, neg(t)))) else CN), t
        return A, t
    # turn round
    far = colC == CF
    if colB == BE1:
        if far: mv = {'A': (B0, c), 'B': (A, c), 'C': (CN, c)}
        else:   mv = {'A': (CN, t), 'B': (A, c), 'C': (B0, (0, 0))}
    else:
        ct = add(c, neg(t))
        if far: mv = {'A': (B0, ct), 'B': (A, ct), 'C': (CN, ct)}
        else:   mv = {'A': (CN, (0, 0)), 'B': (A, ct), 'C': (B0, neg(t))}
    return mv[role]

def move(g, p, f, act):
    if act is None or act == (0, 0): return p
    for w in g.adj[p]:
        dv = (g.ax[w][0] - g.ax[p][0], g.ax[w][1] - g.ax[p][1])
        if fwd(f, dv) == act: return w
    return None  # a move to a missing node: an error of the design

def run(a, b, rng, rounds):
    g = Grid(a, b)
    pos = [(0, 0), (0, 1), (1, 0)]  # offset coordinates (column, row): A, B, C
    cols = [INI, INI, INI]
    hist = [(tuple(pos), tuple(cols))]
    for t in range(rounds):
        frames = [(rng.randrange(6), rng.random() < 0.5) for _ in pos]
        outs = []
        for i in range(3):
            vis, rob = view(g, pos, cols, frames[i], i)
            outs.append(rule(cols[i], vis, rob))
        if any(o[1] is None for o in outs): return g, hist, ("lost", t, pos, cols)
        new = [move(g, pos[i], frames[i], outs[i][1]) for i in range(3)]
        if None in new: return g, hist, ("badmove", t, pos, cols, outs)
        pos = new; cols = [o[0] for o in outs]
        hist.append((tuple(pos), tuple(cols)))
    return g, hist, None

def canon(state):
    ps, cs = state
    return tuple(sorted(zip(ps, cs)))

def check(a, b, seeds=3):
    for seed in range(seeds):
        rng = random.Random(1009 * a + 9173 * b + seed)
        g, hist, err = run(a, b, rng, 20 * a * b + 60)
        if err: return ("error", seed, err)
        first = {}; per = None
        for t, s in enumerate(hist):
            k = canon(s)
            if k in first: per = (first[k], t); break
            first[k] = t
        if per is None: return ("no period", seed)
        t0, t1 = per
        seen = {p for (ps, _) in hist[t0:t1] for p in ps}
        if len(seen) != a * b: return ("not covered", seed, sorted(set(g.nodes) - seen)[:6])
    return ("ok", t1 - t0, t0)

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = 0; per = {}
    for a in range(lo, hi + 1):
        for b in range(lo, hi + 1):
            r = check(a, b)
            if r[0] != "ok":
                bad += 1
                if bad <= 5: print(a, b, r)
            else: per[(a, b)] = r[1:]
    print("grids", (hi - lo + 1) ** 2, "bad", bad)
    print([(k, per[k]) for k in list(per)[:8]])
