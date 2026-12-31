"""Checks for proof/grid-ssync-async-separation.md (grid, phi = 1, exclusive, SSYNC).

Part 1: the three geometric facts used by Theorem 1 (exhaustive for rings d <= 40).
Part 2: a demonstration (not a proof): the adversary of Theorem 1 (round-robin, one robot per
round, isolated wall-free movers sent away from u in the L-infinity sense) run against random
rule tables with n robots and c colours.  We record the deepest square Q_d entered and check
the invariant P(j): |robots in Q_{D-2j}| <= n - j at all times.
"""
import random, itertools

DIRS = [(1,0),(0,1),(-1,0),(0,-1)]
linf = lambda p: max(abs(p[0]), abs(p[1]))

def part1(R=40):
    for x in range(-R, R+1):
        for y in range(-R, R+1):
            p = (x, y); d = linf(p)
            nb = [(x+a, y+b) for a, b in DIRS]
            assert all(abs(linf(q) - d) <= 1 for q in nb)                 # fact (a)
            assert sum(linf(q) < d for q in nb) <= 1                      # fact (b)
            if d > 0: assert any(linf(q) > d for q in nb)                  # fact (c)
    print("part 1: facts (a), (b), (c) hold for all nodes with L-inf <= %d" % R)

def rot(v, k):            # rotate a direction vector by k quarter turns
    x, y = v
    for _ in range(k): x, y = -y, x
    return (x, y)

def part2(trials=300, steps=4000, seed=1):
    rng = random.Random(seed)
    worst_ratio = 0
    for t in range(trials):
        n = rng.randint(2, 5); c = rng.randint(1, 4); D = 2*n
        table = {}
        def rule(view):   # view: own colour + 4 neighbour states in the robot's (rotated) frame
            if view not in table:
                table[view] = (rng.randrange(5), rng.randrange(c))   # 4 = idle
            return table[view]
        # robots start in a compact blob far from u = (0,0), outside Q_D
        base = (D + 3 + rng.randint(0, 3), rng.randint(-3, 3))
        cells = set()
        while len(cells) < n:
            cells.add((base[0] + rng.randint(0, 2), base[1] + rng.randint(0, 2)))
        pos = list(cells); col = [rng.randrange(c) for _ in range(n)]
        mind = min(linf(p) for p in pos)
        for s in range(steps):
            i = s % n
            occ = {p: k for k, p in enumerate(pos)}
            p = pos[i]
            k = rng.randrange(4)           # adversary frame (self-inconsistent rotation)
            glob = [occ.get((p[0]+a, p[1]+b)) for a, b in DIRS]
            isolated = all(g is None for g in glob)
            if isolated:
                # all rotations give the same view; pick the frame after seeing the rule
                view = (col[i], None, None, None, None)
                d, nc = rule(view)
                col[i] = nc
                if d < 4:
                    away = [v for v in DIRS if linf((p[0]+v[0], p[1]+v[1])) > linf(p)]
                    v = away[0]
                    pos[i] = (p[0]+v[0], p[1]+v[1])
            else:
                local = tuple(None if glob[(j + k) % 4] is None else col[glob[(j + k) % 4]] for j in range(4))
                d, nc = rule((col[i],) + local)
                col[i] = nc
                if d < 4:
                    v = DIRS[(d + k) % 4]
                    q = (p[0]+v[0], p[1]+v[1])
                    if q in occ: break     # collision: algorithm not exclusive, stop this run
                    pos[i] = q
            for j in range(n + 1):
                cnt = sum(linf(q) <= D - 2*j for q in pos)
                assert cnt <= n - j, (t, s, j, cnt)
            mind = min(mind, min(linf(q) for q in pos))
        worst_ratio = max(worst_ratio, (D - mind) / D)
    print("part 2: %d random algorithms, invariant P(j) never violated; deepest penetration "
          "into Q_D was %.2f of D" % (trials, worst_ratio))

if __name__ == "__main__":
    part1(); part2()
