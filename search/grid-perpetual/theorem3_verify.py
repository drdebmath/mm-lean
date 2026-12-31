"""Independent check of the table found by theorem3_search.c (run D: broad run, MAXV = 11),
with the simulator of marker_walker.py (the canonical-view model of
Assemble/LuminousGridPerpetual.lean: least rotated copy, a rotation realising it, the
scheduler's choices at symmetric views reported).

The rule is written relationally (relative to the walls and to the other robot), hence it is
rotation-equivariant and is a rule on the canonical views.  For every square or rectangular grid
m x n in the given range, every configuration of two robots (towers included, both colours) is
a candidate designated start; the functional graph of the (deterministic, see below) step is
computed and the cycles are checked for coverage.  Reported per grid: whether some cycle covers
every node, its period, whether a scheduler choice, a tower or an edge swap ever occurs on it.
"""
import sys, time
import marker_walker as M

WALL = M.WALL
# (wt, rel, own, oc) -> (colour, move); same codes as theorem3_search.c
TABLE = {
    (0, 2, 0, 0): (1, 2), (0, 2, 0, 1): (0, 2), (0, 2, 1, 0): (1, 4),
    (1, 0, 0, 0): (0, 1), (1, 0, 1, 0): (1, 3),
    (1, 2, 0, 0): (0, 2), (1, 2, 1, 0): (0, 1),
    (1, 3, 0, 1): (0, 1), (1, 3, 1, 0): (0, 2),
    (1, 4, 0, 1): (0, 1), (1, 4, 1, 0): (1, 3),
    (2, 0, 0, 0): (1, 2), (2, 0, 1, 0): (0, 1),
}
UNDEF = set()


def rule(own, self_c, nb):
    walls = [d for d in range(4) if nb[d] == WALL]
    occ = [d for d in range(4) if nb[d] != WALL and sum(nb[d]) > 0]
    tower = sum(self_c) >= 2
    if tower:
        oc = 1 if self_c[1] - (own == 1) > 0 else 0
    elif occ:
        oc = 0 if nb[occ[0]][0] else 1
    else:
        oc = 0
    if not walls:
        wt = 0
        rel = 1 if tower else (2 if occ else 0)
        anchor = occ[0] if occ and not tower else 0
    elif len(walls) == 1:
        wt = 1; w = walls[0]; anchor = w
        if tower: rel = 1
        elif not occ: rel = 0
        else:
            p = occ[0]
            rel = 2 if p == (w + 2) % 4 else 3 if p == (w + 3) % 4 else 4
    else:
        wt = 2
        w = walls[0] if (walls[1] - walls[0]) % 4 == 1 else walls[1]
        anchor = w
        rel = 1 if tower else (0 if not occ else (2 if occ[0] == (w + 2) % 4 else 3))
    key = (wt, rel, own, oc)
    if key not in TABLE:
        UNDEF.add(key)
        return (own, None)
    c, mv = TABLE[key]
    if mv == 0: return (c, None)
    if wt == 0:
        if rel < 2: return (c, None)
        return (c, (anchor + mv - 1) % 4)
    if wt == 1: return (c, (anchor + mv) % 4)
    return (c, (anchor + mv + 1) % 4)


M.rule = rule  # step() looks the rule up in the module


def analyse(m, n):
    nodes = [(r, c) for r in range(m) for c in range(n)]
    states = []
    for i, p in enumerate(nodes):
        for q in nodes[i:]:
            for a in range(2):
                for b in range(2):
                    if p == q and a > b: continue
                    states.append(tuple(sorted([(p, a), (q, b)])))
    succ = {}
    choice = {}
    for s in states:
        ch = []
        t = M.step(m, n, list(s), ch)
        succ[s] = tuple(sorted(t))
        choice[s] = bool(ch)
    # cycles of the functional graph
    colour = {}
    best = None
    for s in states:
        if s in colour: continue
        path = []
        x = s
        while x not in colour:
            colour[x] = s; path.append(x); x = succ[x]
        if colour[x] == s:  # new cycle
            cyc = path[path.index(x):]
            cov = {p for c in cyc for (p, _) in c}
            if len(cov) == m * n:
                tower = any(c[0][0] == c[1][0] for c in cyc)
                swap = any(c[0][0] == succ[c][1][0] and c[1][0] == succ[c][0][0] and c[0][0] != c[1][0] for c in cyc)
                chs = any(choice[c] for c in cyc)
                cand = (len(cyc), tower, swap, chs, cyc[0])
                if best is None or (cand[1], cand[2], cand[3]) < (best[1], best[2], best[3]):
                    best = cand
    return best


if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    sq = '-rect' not in sys.argv
    t0 = time.time()
    for m in range(lo, hi + 1):
        for n in (range(m, m + 1) if sq else range(lo, hi + 1)):
            b = analyse(m, n)
            if b is None:
                print(m, n, 'NOT explored by any start')
            else:
                print(m, n, 'explored: period', b[0], 'tower', b[1], 'swap', b[2], 'scheduler choice', b[3], 'start', b[4])
            sys.stdout.flush()
    print('views met outside the table (the robot stays):', sorted(UNDEF))
    print('time %.1fs' % (time.time() - t0))
