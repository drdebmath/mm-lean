"""Referee check 3: the concrete adversary of Theorem 1 on a FINITE grid with walls, against
structured (hand-designed, cooperative) rule tables.  Frames of NON-isolated robots, and of
isolated robots that see a wall, are chosen by an "ally" that prefers the global direction
closest to u (the worst case for the proof).  Isolated wall-free movers go outward.
Start: n robots packed in a block next to the empty block around u (as in the proof's grid).
Checks P(j) (D = 2n) every round, collisions (-> algorithm not exclusive, run discarded).
"""
import random
DIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
Linf = lambda p, u: max(abs(p[0] - u[0]), abs(p[1] - u[1]))

def tables(c):
    # each table: f(own colour, local neighbour states [E,N,W,S in local frame; None empty,
    # 'W' wall, else colour]) -> (local dir 0..3 or 4 idle, new colour)
    def follow(col, v):          # move into the empty node opposite a neighbour (push forward)
        for i, x in enumerate(v):
            if x not in (None, 'W') and v[(i + 2) % 4] is None: return (i + 2) % 4, col
        return 4, col
    def towards(col, v):         # step beside a neighbour: perpendicular slide (caterpillar)
        for i, x in enumerate(v):
            if x not in (None, 'W') and v[(i + 1) % 4] is None: return (i + 1) % 4, (col + 1) % c
        return 0, col             # isolated: try to move "East"
    def colour_relay(col, v):    # colours encode a phase; leader moves when follower signals
        occ = [i for i, x in enumerate(v) if x not in (None, 'W')]
        if not occ: return 0, col
        i = occ[0]; nc = v[i]
        if nc == col: return (i + 2) % 4 if v[(i + 2) % 4] is None else 4, (col + 1) % c
        return i if False else ((i + 1) % 4 if v[(i + 1) % 4] is None else 4), nc
    def rnd_factory(seed):
        rng = random.Random(seed); T = {}
        def f(col, v):
            key = (col, tuple(v))
            if key not in T: T[key] = (rng.randrange(5), rng.randrange(c))
            return T[key]
        return f
    return {"follow": follow, "caterpillar": towards, "relay": colour_relay,
            "rand1": rnd_factory(1), "rand2": rnd_factory(2)}

def run(n, c, name, f, steps=20000, seed=0):
    rng = random.Random(seed)
    D = 2 * n; B = 2 * D + 5; S = B * (n + 3)
    u = (B * 1 + D + 2, B * 1 + D + 2)              # centre of an interior block
    # robots packed just outside that block (worst case: as close as allowed)
    start = [(u[0] + D + 3 + (k % 2), u[1] + k // 2) for k in range(n)]
    pos = start[:]; col = [rng.randrange(c) for _ in range(n)]
    inside = lambda p: 0 <= p[0] < S and 0 <= p[1] < S
    deepest = min(Linf(p, u) for p in pos)
    for t in range(steps):
        i = t % n; p = pos[i]
        occ = {q: k for k, q in enumerate(pos)}
        glob = []
        for a, b in DIRS:
            q = (p[0] + a, p[1] + b)
            glob.append('W' if not inside(q) else (col[occ[q]] if q in occ else None))
        iso = all(g is None for g in glob)
        if iso:
            d, nc = f(col[i], [None] * 4); col[i] = nc
            if d < 4:
                v = next(v for v in DIRS if Linf((p[0] + v[0], p[1] + v[1]), u) > Linf(p, u))
                pos[i] = (p[0] + v[0], p[1] + v[1])
        else:
            best = None
            for k in range(4):                        # ally picks the rotation
                local = [glob[(j + k) % 4] for j in range(4)]
                d, nc = f(col[i], local)
                if d == 4: q = p
                else:
                    v = DIRS[(d + k) % 4]; q = (p[0] + v[0], p[1] + v[1])
                score = Linf(q, u) if inside(q) and q not in occ or q == p else 10**9
                if best is None or score < best[0]: best = (score, q, nc)
            if best[0] == 10**9: return name, "collision/wall (not exclusive)", deepest
            _, q, nc = best; col[i] = nc; pos[i] = q
        for j in range(n + 1):
            assert sum(Linf(q, u) <= D - 2 * j for q in pos) <= n - j, (name, t, j)
        deepest = min(deepest, min(Linf(q, u) for q in pos))
    return name, "ok", deepest

if __name__ == "__main__":
    for n in (2, 3, 4, 5):
        for c in (1, 3):
            for name, f in tables(c).items():
                nm, st, dp = run(n, c, name, f)
                print(f"n={n} c={c} {nm:12s} {st:32s} D={2*n} deepest L-inf reached={dp}")
