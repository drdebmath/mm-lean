"""Independent re-implementation (referee) of Exploration-odd, Lamani,
Potop-Butucaru, Tixeuil, arXiv 0910.0832, Appendix A, Algorithms 5-8.

Written from the paper's text, not from paper.py.  Decisions are computed
from the robot's own position and the (weak-multiplicity) occupancy vector;
the result is an absolute direction +1 / -1 (or 0 = stay, or 'E' = either,
when the robot's view is symmetric).

Interpretation choices (flagged in the review):
  * Algorithm 5 with its evident intent: tower-block / tower-sole -> stay;
    tower present -> Phase 3; else S/A-tower-plan -> Phase 2; else Phase 1.
  * Distance(me, symRobot) = number of edges of the arc between me and my
    twin that contains no other robot ("twin hole").
  * distance(RobotAxes) = edges between me and the non-twin neighbour.
  * Line 23: variant 'fixed' (else-branch only for odd twin hole) or
    'literal' (else-branch for every robot whose twin hole is not even > 2).
  * 'Isolated' in Phase 3: no occupied neighbouring node.
  * Configurations with two towers / a tower of >= 3: everybody stays (the
    paper says nothing; unreachable under SSYNC).
  * CLOSEST: 'hole' (gap to the block) or 'sp' (shortest-path distance to the
    nearest block robot) for line 35.
"""
import sys

CLOSEST = "hole"


def norm(occ):
    return tuple(min(x, 2) for x in occ)


def is_sym(occ):
    n = len(occ)
    return any(all(occ[i] == occ[(s - i) % n] for i in range(n)) for s in range(n))


def axes(occ):
    n = len(occ)
    return [s for s in range(n) if all(occ[i] == occ[(s - i) % n] for i in range(n))]


def view_sym(occ, p):
    n = len(occ)
    return all(occ[(p + i) % n] == occ[(p - i) % n] for i in range(n))


def nxt(occ, p, step):
    """first occupied node from p in direction step (p excluded) and #edges"""
    n = len(occ)
    k = 1
    while occ[(p + step * k) % n] == 0:
        k += 1
    return (p + step * k) % n, k


def spd(n, u, v):
    d = (u - v) % n
    return min(d, n - d)


def runs(occ):
    """maximal runs of consecutive occupied nodes (list of node lists)"""
    n = len(occ)
    occd = [i for i in range(n) if occ[i]]
    if len(occd) == n:
        return [list(range(n))]
    start = [i for i in occd if occ[(i - 1) % n] == 0]
    out = []
    for s in start:
        r = [s]
        while occ[(r[-1] + 1) % n]:
            r.append((r[-1] + 1) % n)
        out.append(r)
    return out


def run_of(occ, p):
    for r in runs(occ):
        if p in r:
            return r


def decide(occ, p, variant="fixed"):
    """returns +1, -1, 0 for the robot(s) on node p"""
    n = len(occ)
    occ = norm(occ)
    occd = [i for i in range(n) if occ[i]]
    towers = [i for i in occd if occ[i] == 2]
    # ---- Algorithm 5 ----
    if towers:
        if len(towers) != 1 or len(occd) != 3:
            return 0
        T = towers[0]
        singles = [i for i in occd if i != T]
        # tower-block
        if occ[(T + 1) % n] == 1 and occ[(T - 1) % n] == 1:
            return 0
        # tower-sole: symmetric and an 1.block (run of >= 2) without the tower
        if is_sym(occ) and any(len(r) >= 2 and T not in r for r in runs(occ)):
            return 0
        return phase3(occ, p, T, singles)
    if is_sym(occ):
        twin, D, side = sym_struct(occ)
        # S-tower-plan: two 1.blocks sharing a hole of size 1 (one node)
        blocks = [r for r in runs(occ) if len(r) >= 2]
        if len(blocks) == 2:
            b1, b2 = blocks
            if (occ[(b1[-1] + 2) % n] and (b1[-1] + 2) % n == b2[0]) or (occ[(b2[-1] + 2) % n] and (b2[-1] + 2) % n == b1[0]):
                # Algorithm 7 line 2-3
                return toward(occ, p, twin[p]) if D[p] == 2 else 0
        return phase1_sym(occ, p, twin, D, side, variant)
    # A-tower-plan: not symmetric, a 1.block of size 3 having an isolated robot at distance 2
    blocks = [r for r in runs(occ) if len(r) == 3]
    if blocks and len(occd) == 4:
        b = blocks[0]
        iso = [i for i in occd if i not in b][0]
        if spd(n, iso, b[0]) == 2 or spd(n, iso, b[2]) == 2:
            if p != b[1]:
                return 0
            # move to the adjacent node that has no robot at distance 2 (other than via block)
            # runs are listed in + order: b[0] = b[1]-1, b[2] = b[1]+1
            return -1 if occ[(b[2] + 2) % n] else +1
    return phase1_asym(occ, p)


def sym_struct(occ):
    n = len(occ)
    s = axes(occ)
    assert len(s) == 1
    s = s[0]
    occd = [i for i in range(n) if occ[i]]
    twin = {i: (s - i) % n for i in occd}
    D, side = {}, {}
    for i in occd:
        for step in (+1, -1):
            q, k = nxt(occ, i, step)
            if q == twin[i]:
                D[i] = k
            else:
                side[i] = k
    return twin, D, side


def toward(occ, p, q):
    """direction from p into the hole shared with q (q is a cyclic neighbour)"""
    return +1 if nxt(occ, p, +1)[0] == q else -1


def phase1_sym(occ, p, twin, D, side, variant):
    n = len(occ)
    occd = sorted(D)
    Ev = [i for i in occd if D[i] % 2 == 0]
    Od = [i for i in occd if D[i] % 2 == 1]
    assert len(Ev) == 2 and len(Od) == 2
    E, O = D[Ev[0]], D[Od[0]]
    c = side[p]
    tw = toward(occ, p, twin[p])
    if E == O + 1:
        if c % 2 == 0:
            if D[p] % 2 == 0:
                return tw if D[p] > 2 else -tw
            return 0
        if c != 1:
            return -tw if D[p] % 2 == 1 else 0
        return tw if D[p] % 2 == 0 else 0
    # line 22-31
    if D[p] % 2 == 0 and D[p] > 2:
        r = run_of(occ, p)
        return tw if len(r) >= 2 else 0
    if variant == "fixed" and D[p] % 2 == 0:
        return 0
    r = run_of(occ, p)
    if any(x != p and x != twin[p] for x in r):
        return 0
    return -tw


def phase1_asym(occ, p):
    n = len(occ)
    occd = [i for i in range(n) if occ[i]]
    # gaps along + direction
    g = {i: nxt(occ, i, +1)[1] for i in occd}
    d = min(g.values())
    # d.blocks = maximal chains of gaps equal to d
    dg = [i for i in occd if g[i] == d]
    if len(dg) == 1:
        a = dg[0]
        b = nxt(occ, a, +1)[0]
        block = {a, b}
        isos = [i for i in occd if i not in block]
        if CLOSEST == "hole":
            dist = {i: min(nxt(occ, i, s)[1] for s in (+1, -1) if nxt(occ, i, s)[0] in block) for i in isos}
        else:
            dist = {i: min(spd(n, i, a), spd(n, i, b)) for i in isos}
        m = min(dist.values())
        cl = [i for i in isos if dist[i] == m]
        if len(cl) != 1 or p != cl[0]:
            return 0
        # move toward the block taking the shortest path
        if CLOSEST == "hole":
            for s in (+1, -1):
                if nxt(occ, p, s)[0] in block:
                    return s
        tgt = a if spd(n, p, a) <= spd(n, p, b) else b
        return +1 if (tgt - p) % n <= n // 2 else -1
    if len(dg) == 2:
        x, y = dg
        if nxt(occ, x, +1)[0] == y or nxt(occ, y, +1)[0] == x:
            first = x if nxt(occ, x, +1)[0] == y else y
            mid = nxt(occ, first, +1)[0]
            last = nxt(occ, mid, +1)[0]
            iso = [i for i in occd if i not in (first, mid, last)][0]
            if d > 1:
                if p == first:
                    return +1
                if p == last:
                    return -1
                return 0
            if p != iso:
                return 0
            k1 = nxt(occ, iso, +1)[1]  # to first
            k2 = nxt(occ, iso, -1)[1]  # to last
            # at least two (empty) nodes between me and the block on the shortest path
            if min(k1, k2) - 1 >= 2:
                return +1 if k1 < k2 else -1
            return 0
    return 0


def phase3(occ, p, T, singles):
    n = len(occ)
    if p == T:
        return 0
    h = (n - 1) // 2
    dist = {s: spd(n, s, T) for s in singles}
    other = [s for s in singles if s != p][0]
    def away(s):  # direction away from tower along shortest path
        return -1 if (T - s) % n <= n // 2 else +1
    if 1 not in dist.values():
        guide = any(occ[(T + e) % n] == 0 and occ[(T + 2 * e) % n] == 1 and occ[(T + 3 * e) % n] == 0
                    and occ[(T + 4 * e) % n] == 1 for e in (+1, -1))
        if guide:
            if dist[p] != 2:
                q, k = None, None
                for s in (+1, -1):
                    qq, kk = nxt(occ, p, s)
                    if qq == other:
                        if k is None or kk < k:
                            q, k, ds = qq, kk, s
                if k is not None and k >= 2:
                    return ds
            return 0
        if dist[p] == 2:
            inblock = occ[(p + 1) % n] or occ[(p - 1) % n]
            return -away(p) if inblock else away(p)
        if 2 not in dist.values():
            isolated = not (occ[(p + 1) % n] or occ[(p - 1) % n])
            if isolated and dist[p] != h:
                return away(p)
        return 0
    if dist[p] == 1:
        return 0
    for s in (+1, -1):
        if nxt(occ, p, s)[0] == T:
            return s
    return 0


def occ_of(n, pos):
    o = [0] * n
    for x in pos:
        o[x] += 1
    return o
