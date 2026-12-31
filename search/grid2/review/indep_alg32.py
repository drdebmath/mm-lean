"""Referee's independent simulator for the 3-robot, 2-colour algorithm of proof/grid-two-robots.md, Section 4.2.

Written from the report's TEXT only (rules 1-7 and the five-round hand-over table); it does not import any of
the author's code (alg32.py, main2.py, model.py).

Model (Nagahama-Ooshita-Inoue, FSYNC, phi = 1, no chirality, towers allowed):
  * a robot's view in a frame g is (own colour, multiset on own node, multisets of the 4 neighbours in local
    order N,E,S,W of the frame), a missing neighbour being None (wall);
  * the robot obtains all 8 frames (the dihedral group D4); the scheduler picks any frame and the rule is
    applied to the view in that frame; the local direction returned is mapped back by g.  So the set of
    possible outcomes of a robot is { g(rule(view_g)) : g in D4 }.  If this set has more than one element the
    scheduler (adversary) chooses, independently per robot; the DFS below explores every choice.
  * rules are written as guards on the local view; we record every guard that matches, to detect conflicts.

Directions: 0 = N, 1 = E, 2 = S, 3 = W (world rows grow southwards).  Colours: 'W', 'K'.
"""
import sys
from collections import Counter

DV = [(-1, 0), (0, 1), (1, 0), (0, -1)]
SYMS = [tuple((i + k) % 4 for i in range(4)) for k in range(4)] + \
       [tuple((k - i) % 4 for i in range(4)) for k in range(4)]   # local index j -> world index g[j]
opp = lambda d: (d + 2) % 4

def ms(*cols):
    return tuple(sorted(cols))

EMPTY = ()
SW, SK, TWK = ms('W'), ms('K'), ms('K', 'W')


# ---------------------------------------------------------------- rules (local view -> action), from the text
# action: (new colour, local direction or None for stay).  Each guard returns an action or None (no match).
def occ(nb): return [d for d in range(4) if nb[d] is not None and nb[d] != EMPTY]
def walls(nb): return [d for d in range(4) if nb[d] is None]
def with_ms(nb, m): return [d for d in occ(nb) if nb[d] == m]

def r1_follow(c, me, nb):          # W alone, only occupied neighbour a single K: move towards it
    if c == 'W' and me == SW and len(occ(nb)) == 1 and with_ms(nb, SK):
        return ('W', with_ms(nb, SK)[0])

def r2_leader(c, me, nb):          # K alone, only occupied neighbour a single W
    if c == 'K' and me == SK and len(occ(nb)) == 1 and with_ms(nb, SW):
        a = with_ms(nb, SW)[0]
        return ('K', a) if nb[opp(a)] is None else ('K', opp(a))

# rule 3 (arrival: stay) and the "stay" items of rules 5, 6, 7 are "no rule" (not enabled).

def r4_descent(c, me, nb):         # W alone, one K and one W neighbour, beside a wall: move towards K
    # TEXT IS AMBIGUOUS ("beside a wall"); the hand-over table (round t+1) forces a different action on the
    # view K-ahead / W-beside / wall-opposite-W, so rule 4 is read as: the node opposite the K is a wall.
    if c == 'W' and me == SW and len(occ(nb)) == 2 and len(with_ms(nb, SK)) == 1 and len(with_ms(nb, SW)) == 1:
        d = with_ms(nb, SK)[0]
        if nb[opp(d)] is None:
            return ('W', d)

def r4_loose(c, me, nb):           # the literal reading of rule 4 (any wall); used only in variant 'loose'
    if c == 'W' and me == SW and len(occ(nb)) == 2 and len(with_ms(nb, SK)) == 1 and len(with_ms(nb, SW)) == 1 \
            and walls(nb):
        return ('W', with_ms(nb, SK)[0])

def r5_marker_K_tower(c, me, nb):  # K alone beside the tower {W,K}: step onto it, turn W
    if c == 'K' and me == SK and len(occ(nb)) == 1 and with_ms(nb, TWK):
        return ('W', with_ms(nb, TWK)[0])

def r5_marker_W_turnK(c, me, nb):  # W alone beside a single W, at a wall: turn K
    if c == 'W' and me == SW and len(occ(nb)) == 1 and with_ms(nb, SW) and walls(nb):
        return ('K', None)

def r6_tower(c, me, nb):
    if me != TWK or len(occ(nb)) != 1:
        return None
    if with_ms(nb, SK):            # beside a single K: both move to the node opposite K, unless it is a wall
        d = opp(with_ms(nb, SK)[0])
        return None if nb[d] is None else (c, d)
    if with_ms(nb, SW):            # beside a single W: the K robot moves away from the wall into the column
        if c == 'W':
            return None
        cand = [opp(w) for w in walls(nb) if nb[opp(w)] == EMPTY]
        if len(cand) != 1:
            raise RuntimeError('rule 6 split: no unique "away from the wall" direction %r' % (nb,))
        return ('K', cand[0])

# hand-over table rows, transcribed as rules on the views they describe
def g_t_leader(c, me, nb):         # round t, leader at (1,0): K ahead, W behind, wall beside -> turn W, step away from wall
    if c == 'K' and me == SK and len(occ(nb)) == 2 and len(with_ms(nb, SK)) == 1 and len(with_ms(nb, SW)) == 1:
        a, b = with_ms(nb, SK)[0], with_ms(nb, SW)[0]
        if b == opp(a) and len(walls(nb)) == 1:
            return ('W', opp(walls(nb)[0]))

def g_t1_10(c, me, nb):            # round t+1, robot at (1,0): K ahead, W beside, wall opposite W -> turn K, move to K
    if c == 'W' and me == SW and len(occ(nb)) == 2 and len(with_ms(nb, SK)) == 1 and len(with_ms(nb, SW)) == 1:
        a, b = with_ms(nb, SK)[0], with_ms(nb, SW)[0]
        if nb[opp(b)] is None and nb[opp(a)] is not None:
            return ('K', a)

def g_t1_11(c, me, nb):            # round t+1, robot at (1,1): W alone, only neighbour a single W, no wall -> turn K
    if c == 'W' and me == SW and len(occ(nb)) == 1 and with_ms(nb, SW) and not walls(nb):
        return ('K', None)

def g_t2_10(c, me, nb):            # round t+2, robot at (1,0): two K neighbours (perpendicular), one wall -> turn W, step to the empty node
    if c == 'K' and me == SK and len(occ(nb)) == 2 and len(with_ms(nb, SK)) == 2 and len(walls(nb)) == 1:
        e = [d for d in range(4) if nb[d] == EMPTY]
        if len(e) == 1:
            return ('W', e[0])

def g_t2_11(c, me, nb):            # round t+2, robot at (1,1): K alone, only neighbour a single K, no wall -> turn W
    if c == 'K' and me == SK and len(occ(nb)) == 1 and with_ms(nb, SK) and not walls(nb):
        return ('W', None)

def g_t3_20(c, me, nb):            # round t+3, robot at (2,0): W alone, sees nobody, one wall -> turn K, step away from wall
    if c == 'W' and me == SW and not occ(nb) and len(walls(nb)) == 1:
        return ('K', opp(walls(nb)[0]))

RULES_STRICT = [r1_follow, r2_leader, r4_descent, r5_marker_K_tower, r5_marker_W_turnK, r6_tower,
                g_t_leader, g_t1_10, g_t1_11, g_t2_10, g_t2_11, g_t3_20]
RULES_LOOSE = [r if r is not r4_descent else r4_loose for r in RULES_STRICT]


# ---------------------------------------------------------------- simulator
class Bad(Exception):
    pass

def world_nb(M, r, c, m, n):
    out = []
    for dr, dc in DV:
        rr, cc = r + dr, c + dc
        out.append(None if not (0 <= rr < m and 0 <= cc < n) else M.get((rr, cc), EMPTY))
    return out

def outcomes(rules, conf, i, m, n, stats):
    """set of (new colour, new node) for robot i over all 8 frames; checks rule conflicts."""
    M = {}
    for (r, c, k) in conf:
        M.setdefault((r, c), []).append(k)
    M = {p: tuple(sorted(v)) for p, v in M.items()}
    r, c, k = conf[i]
    me = M[(r, c)]
    wn = world_nb(M, r, c, m, n)
    res = set()
    for g in SYMS:
        loc = [wn[g[j]] for j in range(4)]
        hits = [(f.__name__, a) for f in rules for a in [f(k, me, loc)] if a is not None]
        if len(hits) > 1:
            raise Bad('rule conflict %r on view %r' % (hits, (k, me, loc)))
        if not hits:
            res.add((k, (r, c)))
            continue
        name, (nk, d) = hits[0]
        stats.setdefault((k, me, tuple(loc)), name)
        if d is None:
            res.add((nk, (r, c)))
        else:
            wd = g[d]
            q = (r + DV[wd][0], c + DV[wd][1])
            if not (0 <= q[0] < m and 0 <= q[1] < n):
                raise Bad('move into a wall')
            res.add((nk, q))
    return res

def run(rules, init, m, n, maxrounds=None):
    """FSYNC run.  Every robot's outcome set (over the 8 frames) must be a singleton: otherwise the scheduler
    has a choice, which we report as BRANCH (the claim is that the algorithm is deterministic).
    Returns (status, rounds, branching, enabled views)."""
    maxrounds = maxrounds or 40 * m * n + 200
    stats = {}
    conf = tuple(sorted(init))
    vis = {(r, c) for r, c, _ in conf}
    seen = {conf}
    for t in range(maxrounds):
        outs = [outcomes(rules, conf, i, m, n, stats) for i in range(len(conf))]
        if any(len(o) > 1 for o in outs):
            return ('BRANCH', t, 1, stats)
        enabled = any(o != {(conf[i][2], (conf[i][0], conf[i][1]))} for i, o in enumerate(outs))
        if not enabled:
            return ('OK' if len(vis) == m * n else 'TERMINATED-UNEXPLORED', t, 0, stats)
        conf = tuple(sorted((q[0], q[1], k) for o in outs for (k, q) in o))
        vis |= {(r, c) for r, c, _ in conf}
        if conf in seen:
            return ('CYCLE', t, 0, stats)
        seen.add(conf)
    return ('TOO-LONG', maxrounds, 0, stats)

def canon_view(v):
    """class of a world view under D4, for counting distinct enabled view classes"""
    k, me, loc = v
    return min((k, me, tuple(str(loc[g[j]]) for j in range(4))) for g in SYMS)

INIT = [(0, 0, 'K'), (2, 0, 'W'), (3, 0, 'K')]
INIT_T = [(0, 0, 'K'), (0, 2, 'W'), (0, 3, 'K')]    # the same formation along the north side

if __name__ == '__main__':
    H = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    variant = sys.argv[2] if len(sys.argv) > 2 else 'strict'
    rules = RULES_STRICT if variant == 'strict' else RULES_LOOSE
    allv = {}
    fails = []
    cnt = 0
    for m in range(2, H + 1):
        for n in range(2, H + 1):
            init = INIT if m >= 4 else (INIT_T if n >= 4 else None)
            if init is None:
                continue
            cnt += 1
            try:
                st, t, br, stats = run(rules, init, m, n)
            except Bad as e:
                st, t, br, stats = ('BAD: %s' % e, -1, -1, {})
            allv.update(stats)
            if st != 'OK' or br:
                fails.append((m, n, st, t, br))
    print('variant', variant, 'grids', cnt, 'failures', len(fails))
    for f in fails:
        print('  ', f)
    cls = {}
    for v, name in allv.items():
        cls.setdefault(canon_view(v), set()).add(name)
    print('enabled view classes', len(cls))
    for c, names in sorted(cls.items()):
        print('  ', c, sorted(names))
