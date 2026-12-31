#!/usr/bin/env python3
"""
check_final.py -- an arithmetic checker for the hand-derived traces and the
eight-case colour analysis of `proof/torus-two-colours-final.md`.

THIS IS NOT A PROOF.  The report's arguments are hand arguments (position
computations, distance computations, colour bookkeeping); this script only
re-does that arithmetic so that a slip in a hand table can be caught.  Nothing
below is used as a step of any proof.

Model (as in the report):

  * the torus is Z_C x Z_R with C, R >= 6;
  * three robots, each with a colour in {1,2}, on distinct nodes;
  * in each round (FSYNC) every robot looks at its own node and its four
    neighbours, and its rule prescribes a *set* of allowed global moves (the
    adversary then picks one of them);
  * a rule is a pair (move, colour action): the colour action is 'keep' or
    'flip', and it is attached to the table entry (own colour, view type);
  * the rules are *colour relative* ('to_1' = towards the neighbour of colour
    1), which is exactly the D4-equivariant formulation used in the report;
  * exclusivity: no two robots on the same node (collision) and no two robots
    traversing the same edge in opposite directions (swap).  A round that
    violates either rule is illegal.
"""

from itertools import product

E, N, W, S = 0, 1, 2, 3
DELTA = {E: (1, 0), N: (0, 1), W: (-1, 0), S: (0, -1)}
OPP = {E: W, W: E, N: S, S: N}
ALL = (E, N, W, S)

C = 6
R = 6


def norm(p):
    """the node p, reduced modulo C and R."""
    return (p[0] % C, p[1] % R)


def dist(p, q):
    dx = abs(p[0] - q[0])
    dy = abs(p[1] - q[1])
    dx = min(dx, C - dx)
    dy = min(dy, R - dy)
    return dx + dy


def _key(own, nbrs):
    """the table key of a view: (own colour, type descriptor)."""
    occ = [(d, nbrs[d]) for d in ALL if nbrs[d]]
    if not occ:
        return (own, ('V0',))
    if len(occ) == 1:
        return (own, ('V1', occ[0][1]))
    (d1, x1), (d2, x2) = occ
    if (d1 - d2) % 2 == 1:                       # perpendicular
        if x1 == x2:
            return (own, ('V2pe', x1))
        return (own, ('V2p', min(x1, x2), max(x1, x2)))
    if x1 == x2:
        return (own, ('V2oe', x1))
    return (own, ('V2o', min(x1, x2), max(x1, x2)))


def allowed_moves(cfg, pos, colour, table):
    """the set of global moves the adversary may realise for this robot."""
    x, y = pos
    nbrs = []
    for d in ALL:
        dx, dy = DELTA[d]
        nbrs.append(cfg.get(((x + dx) % C, (y + dy) % R), 0))
    occ = [(d, nbrs[d]) for d in ALL if nbrs[d]]
    key = _key(colour, nbrs)
    spec = table[key][0]
    if spec == 'idle':
        return {None}

    if key[1][0] == 'V0':
        return set(ALL) if spec == 'any' else set()

    if key[1][0] == 'V1':
        d = occ[0][0]
        if spec == 'to_neigh':
            return {d}
        if spec == 'from_neigh':
            return {OPP[d]}
        if spec == 'perp':
            return {E, W} if d in (N, S) else {N, S}
        return set()

    if key[1][0] in ('V2p', 'V2o'):
        if spec.startswith('to_') or spec.startswith('from_'):
            c = int(spec[-1])
            d = [dd for dd, cc in occ if cc == c][0]
            return {d} if spec.startswith('to_') else {OPP[d]}
        if spec == 'perp':                        # V2o: the two perpendiculars
            d = occ[0][0]
            return {E, W} if d in (N, S) else {N, S}
        if spec == 'to_any':                      # V2pe: towards one of the two
            return {occ[0][0], occ[1][0]}
        if spec == 'from_both':                   # V2pe: away from both
            return {OPP[occ[0][0]], OPP[occ[1][0]]}
        return set()

    if key[1][0] in ('V2pe', 'V2oe'):
        if spec == 'any':
            return set(ALL)
        if spec == 'to_any':
            return {occ[0][0], occ[1][0]}
        if spec == 'from_both':
            return {OPP[occ[0][0]], OPP[occ[1][0]]}
    return set()


def new_colour(colour, key, table):
    """the colour the robot has after the round."""
    return colour if table[key][1] == 'keep' else 3 - colour


def step(cfg, table, targets):
    """one round with the adversary's moves prescribed by `targets`, a list of
    one target node per robot (in the robot labelling of the caller).
    Returns (newcfg, status)."""
    robots = list(cfg.keys())                  # a fixed labelling
    status = 'ok'
    newpos = []
    for pos, tgt in zip(robots, targets):
        tgt = norm(tgt)
        if tgt == pos:
            newpos.append(pos)
            continue
        dx = (tgt[0] - pos[0]) % C
        dy = (tgt[1] - pos[1]) % R
        if dx == 1 and dy == 0:
            d = E
        elif dx == C - 1 and dy == 0:
            d = W
        elif dy == 1 and dx == 0:
            d = N
        elif dy == R - 1 and dx == 0:
            d = S
        else:
            status = 'not-a-neighbour'
            newpos.append(pos)
            continue
        col = cfg[pos]
        nbrs = []
        for dd in ALL:
            ddx, ddy = DELTA[dd]
            nbrs.append(cfg.get(((pos[0] + ddx) % C, (pos[1] + ddy) % R), 0))
        if d not in allowed_moves(cfg, pos, col, table):
            status = 'illegal-move'
        newpos.append(((pos[0] + DELTA[d][0]) % C, (pos[1] + DELTA[d][1]) % R))
    if len(set(newpos)) < len(newpos):
        status = 'collision'
    else:
        for i in range(len(robots)):
            for j in range(i + 1, len(robots)):
                if (newpos[i] == robots[j] and newpos[j] == robots[i]):
                    status = 'swap'
    newcfg = {}
    for pos, tgt, old in zip(robots, newpos, [cfg[p] for p in robots]):
        col = cfg[pos]
        nbrs = []
        for dd in ALL:
            ddx, ddy = DELTA[dd]
            nbrs.append(cfg.get(((pos[0] + ddx) % C, (pos[1] + ddy) % R), 0))
        newcfg[tgt] = new_colour(col, _key(col, nbrs), table)
    return newcfg, status


def _dir(mid, other):
    dx = (other[0] - mid[0]) % C
    dy = (other[1] - mid[1]) % R
    if dx == 1:
        return (1, 0)
    if dx == C - 1:
        return (-1, 0)
    if dy == 1:
        return (0, 1)
    if dy == R - 1:
        return (0, -1)
    return None


def shape_and_corner(cfg):
    """the shape ('isolated','P','I','L') and, for 'L', the corner node."""
    ps = sorted(cfg.keys())
    ds = [dist(ps[i], ps[j]) for i in range(len(ps)) for j in range(i + 1, len(ps))]
    if min(ds) >= 2:
        return 'isolated', None
    adj = [(ps[i], ps[j]) for i in range(len(ps)) for j in range(i + 1, len(ps))
           if dist(ps[i], ps[j]) == 1]
    if len(adj) == 1:
        return 'P', None
    for a, b in adj:
        for mid, other in ((a, b), (b, a)):
            c = [p for p in ps if p != mid and p != other][0]
            if dist(mid, c) == 1:
                d1 = _dir(mid, other)
                d2 = _dir(mid, c)
                if d1[0] + d2[0] == 0 and d1[1] + d2[1] == 0:
                    return 'I', mid
                return 'L', mid
    return '?', None


def colour_pattern(cfg):
    """'all-same' | 'arms-same' | 'canonical' | 'other', relative to the
    corner of an 'L' shape."""
    sh, corner = shape_and_corner(cfg)
    if sh != 'L':
        return sh
    cols = sorted(cfg.values())
    if len(set(cols)) == 1:
        return 'all-same'
    arms = [cfg[p] for p in cfg if p != corner]
    if arms[0] == arms[1]:
        return 'arms-same'
    return 'canonical'


# ------------------------------------------------------------------ the tables

def table_diag(flip_sigma=False, flip_tau=False, flip_rho=False):
    """the `diag` state: sigma(2) = towards, tau(1) = perpendicular,
    rho(1) = towards the neighbour of colour 1 (the same-coloured arm)."""
    return {
        (2, ('V1', 1)): ('to_neigh', 'flip' if flip_sigma else 'keep'),
        (1, ('V1', 1)): ('perp', 'flip' if flip_tau else 'keep'),
        (1, ('V2p', 1, 2)): ('to_1', 'flip' if flip_rho else 'keep'),
        # entries that the trace never uses:
        (1, ('V1', 2)): ('idle', 'keep'),
        (2, ('V1', 2)): ('idle', 'keep'),
        (1, ('V0',)): ('idle', 'keep'),
        (2, ('V0',)): ('idle', 'keep'),
        (2, ('V2p', 1, 2)): ('idle', 'keep'),
    }


def table_march(flip_sigma=False, flip_tau=False, flip_rho=False):
    """the `march` state: sigma(2) = perpendicular, tau(1) = towards,
    rho(1) = towards the neighbour of colour 2 (the other-coloured arm)."""
    return {
        (2, ('V1', 1)): ('perp', 'flip' if flip_sigma else 'keep'),
        (1, ('V1', 1)): ('to_neigh', 'flip' if flip_tau else 'keep'),
        (1, ('V2p', 1, 2)): ('to_2', 'flip' if flip_rho else 'keep'),
        (1, ('V1', 2)): ('idle', 'keep'),
        (2, ('V1', 2)): ('idle', 'keep'),
        (1, ('V0',)): ('idle', 'keep'),
        (2, ('V0',)): ('idle', 'keep'),
        (2, ('V2p', 1, 2)): ('idle', 'keep'),
    }


# ------------------------------------------------------------------- the traces

# the robots are labelled K (the corner), A (the other-coloured arm),
# B (the same-coloured arm);  gamma = 1, alpha = 2.

DIAG_TRACE = [
    [(0, 0), (-1, 0), (0, 1)],      # round 0
    [(0, 1), (0, 0), (-1, 1)],      # round 1
    [(-1, 1), (0, 1), (-1, 0)],     # round 2
    [(-1, 0), (-1, 1), (0, 0)],     # round 3
    [(0, 0), (-1, 0), (0, 1)],      # round 4  == round 0
]

MARCH_TRACE = [
    [(0, 0), (-1, 0), (0, 1)],      # round 0
    [(-1, 0), (-1, 1), (0, 0)],     # round 1
    [(-1, 1), (0, 1), (-1, 0)],     # round 2
    [(0, 1), (0, 0), (-1, 1)],      # round 3
    [(0, 0), (1, 0), (0, 1)],       # round 4
    [(1, 0), (1, 1), (0, 0)],       # round 5
    [(1, 1), (0, 1), (1, 0)],       # round 6
    [(0, 1), (0, 0), (1, 1)],       # round 7
    [(0, 0), (-1, 0), (0, 1)],      # round 8  == round 0
]

# the two-round cycles of the reading (flip_sigma, flip_tau, flip_rho) = (1,1,0)

DIAG_110 = [
    [(0, 0), (-1, 0), (0, 1)],
    [(0, 1), (0, 0), (-1, 1)],      # round 1
    [(0, 0), (-1, 0), (0, 1)],      # round 2
    [(0, 1), (0, 0), (-1, 1)],      # round 3 == round 1
]

MARCH_110 = [
    [(0, 0), (-1, 0), (0, 1)],
    [(-1, 0), (-1, 1), (0, 0)],     # round 1
    [(0, 0), (-1, 0), (0, 1)],      # round 2 == round 0
]


FAILURES = []


def check(name, cond, extra=''):
    if not cond:
        FAILURES.append(name)
    print('[%s] %s %s' % ('ok  ' if cond else 'FAIL', name, extra))


def run_trace(name, table, trace, rounds, expect=0):
    """run the trace; at the end the configuration must equal the one of
    round `expect` (with the same colours)."""
    cfg = {}
    K, A, B = trace[0]
    cfg[norm(K)] = 1
    cfg[norm(A)] = 2
    cfg[norm(B)] = 1
    visited = set(cfg)
    labels = list(cfg.keys())
    ok = True
    cfgs = [dict(cfg)]
    for i in range(1, rounds + 1):
        targets = trace[i]
        newcfg, status = step(cfg, table, targets)
        if status != 'ok':
            ok = False
            print('    round %d: %s' % (i, status))
        cfg = newcfg
        cfgs.append(dict(cfg))
        visited |= set(cfg)
    want = cfgs[expect]
    check(name, ok and cfg == want,
          '(visited %d nodes: %s)' % (len(visited), sorted(visited)))
    return visited


def state_keys(cfg):
    """the three table keys of the three robots of a canonical 'L' shape,
    as (corner, other-coloured arm, same-coloured arm)."""
    sh, corner = shape_and_corner(cfg)
    if sh != 'L':
        return None
    arms = [p for p in cfg if p != corner]
    out = []
    for pos in [corner] + arms:
        x, y = pos
        nbrs = []
        for d in ALL:
            dx, dy = DELTA[d]
            nbrs.append(cfg.get(((x + dx) % C, (y + dy) % R), 0))
        out.append(_key(cfg[pos], nbrs))
    return out


def arm_colour_roles(cfg):
    """(colour of the corner, colour of the arm that differs from it,
    colour of the arm that equals it)."""
    sh, corner = shape_and_corner(cfg)
    if sh != 'L':
        return None
    arms = [p for p in cfg if p != corner]
    kc = cfg[corner]
    other = [cfg[p] for p in arms if cfg[p] != kc]
    same = [cfg[p] for p in arms if cfg[p] == kc]
    return (kc, other[0] if other else None, same[0] if same else None)


def eight_cases(name, table_for):
    """for the eight readings of the three colour bits, print the successor's
    shape and colour pattern."""
    K, A, B = (0, 0), (-1, 0), (0, 1)
    for s in (0, 1):
        for t in (0, 1):
            for r in (0, 1):
                table = table_for(bool(s), bool(t), bool(r))
                cfg = {norm(K): 1, norm(A): 2, norm(B): 1}
                # the adversary's first choice: the same-coloured arm steps to
                # the West (the canonical `diag` choice) resp. North (the
                # canonical `march` choice)
                if name == 'diag':
                    targets = [(0, 1), (0, 0), (-1, 1)]
                else:
                    targets = [(-1, 0), (-1, 1), (0, 0)]
                newcfg, status = step(cfg, table, targets)
                sh, corner = shape_and_corner(newcfg)
                pat = colour_pattern(newcfg)
                print('    s=%d t=%d r=%d : %s  colours %s  pattern %s  %s'
                      % (s, t, r, sh, sorted(newcfg.values()), pat, status))
                if s == 0 and t == 0 and r == 0:
                    # the reading with no colour change: the successor must be
                    # the same state, and it must lie in one 2x2 block
                    roles = arm_colour_roles(newcfg)
                    keys = state_keys(newcfg)
                    print('        successor roles %s, keys %s'
                          % (roles, keys))
                    if name == 'diag':
                        want = [(1, ('V2p', 1, 2)), (2, ('V1', 1)), (1, ('V1', 1))]
                    else:
                        want = [(1, ('V2p', 1, 2)), (2, ('V1', 1)), (1, ('V1', 1))]
                    check('%s (0,0,0): the successor is the same state' % name,
                          keys == want)
                    block = {(0, 1), (0, 0), (-1, 1), (-1, 0)}
                    if name == 'march':
                        block = {(-1, 0), (-1, 1), (0, 0), (0, 1)}
                    block = set(norm(p) for p in block)
                    check('%s (0,0,0): the successor lies in one 2x2 block' % name,
                          set(newcfg) <= block)


def main():
    global C, R
    print('== the two marches (no colour change) ==')
    for (c, r) in ((6, 6), (6, 9), (9, 9), (12, 12)):
        C, R = c, r
        print(' torus %dx%d' % (c, r))
        run_trace('diag: 4-round cycle in a 2x2 block', table_diag(), DIAG_TRACE, 4)
        run_trace('march: 8-round cycle in a 2x3 block', table_march(), MARCH_TRACE, 8)
    C, R = 6, 6
    print('== the two 2-cycles of the reading (1,1,0) ==')
    run_trace('diag (1,1,0): 2-round cycle',
              table_diag(True, True, False), DIAG_110, 3, expect=1)
    run_trace('march (1,1,0): 2-round cycle',
              table_march(True, True, False), MARCH_110, 2)
    print('== the eight colour readings: the successor of one round ==')
    print(' diag')
    eight_cases('diag', table_diag)
    print(' march')
    eight_cases('march', table_march)
    print()
    if FAILURES:
        print('FAILURES: %d' % len(FAILURES))
        for f in FAILURES:
            print('  ' + f)
    else:
        print('all checks passed')


if __name__ == '__main__':
    main()
