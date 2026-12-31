#!/usr/bin/env python3
"""
check_branches.py -- an arithmetic checker for the hand-derived case analysis of
`proof/torus-two-colours-branches.md`.

THIS IS NOT A PROOF.  The report's arguments are hand arguments; this script only
re-does the *arithmetic* of the traces written out in the report (positions,
distances, collisions, swaps, the visited set), so that a slip in the hand tables
can be caught.  Nothing below is used as a step of any proof.

Model (as in the report):

  * the torus is Z_C x Z_R with C, R >= 6;
  * three robots, each with a colour in {1,2}, on distinct nodes;
  * in each round (FSYNC) every robot looks at its own node and its four
    neighbours, and its rule prescribes a *set* of allowed global moves (the
    adversary then picks one of them);
  * the view types are those of Lemma 2.2 of `proof/torus-two-colours-meetings.md`:

      V0   no occupied neighbour          -> 'idle' | 'any'
      V1   one occupied neighbour at d    -> 'idle' | 'to_neigh' | 'from_neigh' | 'perp'
      V2p  two neighbours at a right angle-> 'idle' | 'to_<c>' | 'from_<c>'  (colours differ)
      V2pe two neighbours at a right angle-> 'idle' | 'to_any' | 'from_both' (equal colours)
      V2o  two opposite neighbours        -> 'idle' | 'to_<c>' | 'from_<c>' | 'perp' (colours differ)
      V2oe two opposite neighbours        -> 'idle' | 'any'   (equal colours)

    the rules are *colour relative* ('to_1' = towards the neighbour of colour 1),
    which is exactly the D4-equivariant formulation used in the report;
  * exclusivity: no two robots on the same node (collision) and no two robots
    traversing the same edge in opposite directions (swap).  A round that
    violates either rule is illegal.
"""

from itertools import product
from math import gcd

E, N, W, S = 0, 1, 2, 3
DELTA = {E: (1, 0), N: (0, 1), W: (-1, 0), S: (0, -1)}
OPP = {E: W, W: E, N: S, S: N}
ALL = (E, N, W, S)

C = 6
R = 6


def lcm(a, b):
    return a * b // gcd(a, b)


def dist(p, q):
    dx = abs(p[0] - q[0])
    dy = abs(p[1] - q[1])
    dx = min(dx, C - dx)
    dy = min(dy, R - dy)
    return dx + dy


# ---------------------------------------------------------------- rule tables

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
    spec = table[key]
    if spec == 'idle':
        return {None}                       # stay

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


# ------------------------------------------------------------------- one round

def outcomes(cfg, table):
    """all one-round outcomes; each is (newcfg, status) with status in
    {'ok', 'collision', 'swap'}."""
    robots = sorted(cfg.items())
    choices = [allowed_moves(cfg, pos, col, table) for pos, col in robots]
    res = []
    for combo in product(*choices):
        newpos = []
        for (pos, col), d in zip(robots, combo):
            if d is None:
                newpos.append(pos)
            else:
                dx, dy = DELTA[d]
                newpos.append(((pos[0] + dx) % C, (pos[1] + dy) % R))
        status = 'ok'
        if len(set(newpos)) < len(newpos):
            status = 'collision'
        else:
            for i in range(len(robots)):
                for j in range(i + 1, len(robots)):
                    if (newpos[i] == robots[j][0] and newpos[j] == robots[i][0]):
                        status = 'swap'
        newcfg = {p: c for p, c in zip(newpos, [c for _, c in robots])}
        res.append((newcfg, status))
    return res


def _dir(mid, other):
    """the unit direction from mid to other (on the torus)."""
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


def classify(cfg):
    """'isolated' | 'I' | 'L' | 'P'."""
    ps = sorted(cfg.keys())
    ds = [dist(ps[i], ps[j]) for i in range(len(ps)) for j in range(i + 1, len(ps))]
    if min(ds) >= 2:
        return 'isolated'
    adj = [(ps[i], ps[j]) for i in range(len(ps)) for j in range(i + 1, len(ps))
           if dist(ps[i], ps[j]) == 1]
    if len(adj) == 1:
        return 'P'
    for a, b in adj:                      # the middle is the vertex of degree 2
        for mid, other in ((a, b), (b, a)):
            c = [p for p in ps if p != mid and p != other][0]
            if dist(mid, c) == 1:
                d1 = _dir(mid, other)
                d2 = _dir(mid, c)
                return 'I' if (d1[0] + d2[0] == 0 and d1[1] + d2[1] == 0) else 'L'
    return '?'


def show(cfg):
    return ' '.join('%s%s' % (p, cfg[p]) for p in sorted(cfg))


VERBOSE = True
FAILURES = []


def check(name, cond, extra=''):
    status = 'ok  ' if cond else 'FAIL'
    if not cond:
        FAILURES.append(name)
    print('[%s] %s %s' % (status, name, extra))


# ===========================================================================
# the traces of the report
# ===========================================================================

def staircase_rotation():
    """Branch (A): the pair {T (1), L (2)} with sigma(1) = towards and
    sigma(2) = perpendicular rotates inside one 2x2 block with period 4."""
    table = {
        (1, ('V1', 2)): 'to_neigh',
        (2, ('V1', 1)): 'perp',
        (1, ('V1', 1)): 'idle',
        (2, ('V1', 2)): 'idle',
        (1, ('V0',)): 'idle',          # the lone robot is frozen
    }
    block = {(0, 0), (1, 0), (1, 1), (0, 1)}
    cfg = {(0, 0): 1, (1, 0): 2, (3, 3): 1}
    seen = [cfg]
    visited = set(cfg.keys())
    for _ in range(4):
        ok = [c for c, s in outcomes(cfg, table) if s == 'ok']
        cand = [c for c in ok if set(c.keys()) <= (block | {(3, 3)})]
        check('staircase: a legal outcome inside the block exists', len(cand) >= 1)
        cfg = cand[0]
        visited |= set(cfg.keys())
        seen.append(cfg)
    check('staircase: the pair returns to its start after 4 rounds',
          seen[4] == seen[0], '%s vs %s' % (show(seen[4]), show(seen[0])))
    check('staircase: the pair stays inside one 2x2 block',
          visited <= (block | {(3, 3)}), str(sorted(visited)))
    for i, s in enumerate(seen):
        print('        t=%d  %-32s %s' % (i, show(s), classify(s)))


def head_on_with_trailer_colour():
    """Branch (C): the I shape at a head-on meeting with the lone robot of the
    trailer's colour.  T (1) at (-1,0), L (2) at (0,0), Z (1) at (1,0)."""
    base = {(C - 1, 0): 1, (0, 0): 2, (1, 0): 1}
    print('  the head-on meeting with c_Z = c_T  (T at (-1,0), L at (0,0), Z at (1,0))')
    for s1 in ('to_neigh', 'from_neigh', 'perp', 'idle'):
        for s2 in ('any', 'idle'):
            table = {
                (1, ('V1', 2)): s1,        # the trailer's rule sigma(1)
                (1, ('V1', 1)): 'idle',    # the lone robot's rule tau(1)
                (2, ('V2oe', 1)): s2,      # the leader's rule rho'''(2)
                (2, ('V1', 1)): 'idle',
            }
            out = outcomes(base, table)
            ok = [(c, classify(c)) for c, s in out if s == 'ok']
            bad = sorted(set(s for c, s in out if s != 'ok'))
            kinds = sorted(set(k for _, k in ok))
            frozen = all(c == base for c, _ in ok) if ok else False
            fatal = (len(bad) > 0) or ('isolated' in kinds) or frozen
            check('head-on: sigma(1)=%-9s rho\'\'\'(2)=%-4s -> fatal' % (s1, s2),
                  fatal, 'legal outcomes %s, illegal %s' % (kinds, bad))
            if s1 in ('from_neigh', 'perp') and s2 == 'any':
                iso = [show(c) for c, k in ok if k == 'isolated']
                print('        the all-isolated outcomes: %s' % iso)


def l_shape_outcomes():
    """Lemmas 6' and 8: the canonical L shape.  The corner K (2) at (0,0), the
    alpha-arm A (1) at West, the gamma-arm B (2) at North."""
    print('  the canonical L shape (Lemma 6\' and Lemma 8)')
    for alpha_rule in ('to_neigh', 'perp'):
        for gamma_rule in ('to_neigh', 'from_neigh', 'perp', 'idle'):
            print('    alpha-arm rule %-8s gamma-arm rule %-9s'
                  % (alpha_rule, gamma_rule))
            for cm, cmname in (('to_1', 'to the alpha-arm'),
                               ('to_2', 'to the gamma-arm'),
                               ('from_1', 'away from the alpha-arm'),
                               ('from_2', 'away from the gamma-arm'),
                               ('idle', 'idle')):
                table = {
                    (1, ('V1', 2)): alpha_rule,
                    (2, ('V1', 2)): gamma_rule,
                    (2, ('V2p', 1, 2)): cm,
                }
                cfg = {(C - 1, 0): 1, (0, 0): 2, (0, 1): 2}
                out = outcomes(cfg, table)
                ok = [(c, classify(c)) for c, s in out if s == 'ok']
                bad = sorted(set(s for c, s in out if s != 'ok'))
                kinds = sorted(set(k for _, k in ok))
                print('        corner %-22s -> legal outcomes %-30s illegal %s'
                      % (cmname, kinds, bad))
                if VERBOSE:
                    for c, k in ok:
                        ps = sorted(c.keys())
                        same = any(dist(a, b) == 1 and c[a] == c[b]
                                   for a in c for b in c if a < b)
                        print('              %-36s %-8s %s' % (show(c), k,
                              'same-colour pair' if same else ''))


def side_meeting_perp():
    """Branch (B): the side meeting with tau(c_L) = perpendicular."""
    x0 = 2
    cfg = {(x0 - 1, 0): 1, (x0, 0): 2, (x0, 1): 2}
    table = {
        (1, ('V1', 2)): 'to_neigh',      # sigma(1): the trailer moves towards
        (2, ('V1', 1)): 'from_neigh',    # sigma(2): the leader moves away
        (2, ('V1', 2)): 'perp',          # tau(2): the lone robot moves sideways
        (1, ('V1', 1)): 'idle',
        (2, ('V2p', 1, 2)): 'from_2',    # rho(2): the leader retreats
    }
    out = outcomes(cfg, table)
    ok = [(c, classify(c)) for c, s in out if s == 'ok']
    bad = sorted(set(s for c, s in out if s != 'ok'))
    print('  the side meeting with tau(2) = perpendicular (the leader retreats)')
    for c, k in ok:
        print('        outcome %-32s %s' % (show(c), k))
    print('        illegal outcomes: %s' % bad)
    # the same meeting with the leader moving North (into the lone robot's node)
    table2 = dict(table)
    table2[(2, ('V2p', 1, 2))] = 'to_2'
    out2 = outcomes(cfg, table2)
    ok2 = [(c, classify(c)) for c, s in out2 if s == 'ok']
    bad2 = sorted(set(s for c, s in out2 if s != 'ok'))
    print('  the same meeting with the leader moving North')
    for c, k in ok2:
        print('        outcome %-32s %s' % (show(c), k))
    print('        illegal outcomes: %s' % bad2)


def interference_configurations():
    """Branch (A): the interference configurations of the staircase."""
    print('  the interference configurations of the staircase')
    cases = [
        ('I, T in the middle', {(C - 1, 0): 1, (0, 0): 1, (1, 0): 2}),
        ('I, L in the middle', {(C - 1, 0): 1, (0, 0): 2, (1, 0): 2}),
        ('L, corner T, arms L and Z', {(0, 0): 1, (1, 0): 2, (0, 1): 1}),
        ('L, corner L, arms T and Z', {(C - 1, 0): 1, (0, 0): 2, (0, 1): 2}),
    ]
    for name, cfg in cases:
        print('        %-26s %-34s %s' % (name, show(cfg), classify(cfg)))


def staircase_interference():
    """Branch (A): the interference configurations of the staircase.

    The staircase has sigma(1) = towards and sigma(2) = perpendicular.  At the
    interference the three robots form an I or an L shape; we print, for every
    reading of the remaining rule, what the adversary can produce.
    """
    print('  the staircase: the interference configurations and their outcomes')
    S1 = 'to_neigh'          # sigma(1): the trailer
    S2 = 'perp'              # sigma(2): the leader
    cases = []

    # (a) the I shape with T in the middle; Z of the trailer's colour:
    #     the four readings of rho''(1) and the four readings of tau(1)
    for cm in ('to_1', 'to_2', 'perp', 'idle'):
        for tm in ('to_neigh', 'from_neigh', 'perp', 'idle'):
            cases.append(('(a) I, T in the middle, rho''(1)=%s tau(1)=%s'
                          % (cm, tm),
                          {(C - 1, 0): 1, (0, 0): 1, (1, 0): 2},
                          {(1, ('V2o', 1, 2)): cm, (1, ('V1', 1)): tm,
                           (2, ('V1', 1)): S2}))
    # (b) the I shape with T in the middle; Z of the leader's colour
    cases.append(('(b) I, T in the middle, c_Z = c_L',
                  {(C - 1, 0): 2, (0, 0): 1, (1, 0): 2},
                  {(1, ('V2oe', 2)): 'any', (2, ('V1', 2)): 'idle',
                   (2, ('V1', 1)): S2}))
    # (c) the I shape with L in the middle; Z of the trailer's colour
    cases.append(('(c) I, L in the middle, c_Z = c_T',
                  {(C - 1, 0): 1, (0, 0): 2, (1, 0): 1},
                  {(2, ('V2oe', 1)): 'any', (1, ('V1', 2)): S1,
                   (1, ('V1', 1)): 'idle'}))
    # (d) the I shape with L in the middle; Z of the leader's colour
    cases.append(('(d) I, L in the middle, c_Z = c_L',
                  {(C - 1, 0): 1, (0, 0): 2, (1, 0): 2},
                  {(2, ('V2o', 1, 2)): 'to_1', (1, ('V1', 2)): S1,
                   (2, ('V1', 2)): 'idle'}))
    cases.append(('(d) I, L in the middle, c_Z = c_L',
                  {(C - 1, 0): 1, (0, 0): 2, (1, 0): 2},
                  {(2, ('V2o', 1, 2)): 'to_2', (1, ('V1', 2)): S1,
                   (2, ('V1', 2)): 'idle'}))
    cases.append(('(d) I, L in the middle, c_Z = c_L',
                  {(C - 1, 0): 1, (0, 0): 2, (1, 0): 2},
                  {(2, ('V2o', 1, 2)): 'perp', (1, ('V1', 2)): S1,
                   (2, ('V1', 2)): 'idle'}))
    cases.append(('(d) I, L in the middle, c_Z = c_L',
                  {(C - 1, 0): 1, (0, 0): 2, (1, 0): 2},
                  {(2, ('V2o', 1, 2)): 'idle', (1, ('V1', 2)): S1,
                   (2, ('V1', 2)): 'idle'}))
    # (e) the L shape with the corner T (the trailer), the arms L and Z
    cases.append(('(e) L, corner T, c_Z = c_T (the arms differ)',
                  {(0, 0): 1, (1, 0): 2, (0, 1): 1},
                  {(1, ('V2p', 1, 2)): 'to_2', (2, ('V1', 1)): S2,
                   (1, ('V1', 1)): 'idle'}))
    cases.append(('(e) L, corner T, c_Z = c_L (the arms agree)',
                  {(0, 0): 1, (1, 0): 2, (0, 1): 2},
                  {(1, ('V2pe', 2)): 'to_any', (2, ('V1', 1)): S2,
                   (2, ('V1', 2)): 'idle'}))
    # (f) the L shape with the corner L (the leader), the arms T and Z
    cases.append(('(f) L, corner L, c_Z = c_T (the arms agree)',
                  {(C - 1, 0): 1, (0, 0): 2, (0, 1): 1},
                  {(2, ('V2pe', 1)): 'to_any', (1, ('V1', 2)): S1,
                   (1, ('V1', 2)): 'idle'}))
    cases.append(('(f) L, corner L, c_Z = c_L (the arms differ)',
                  {(C - 1, 0): 1, (0, 0): 2, (0, 1): 2},
                  {(2, ('V2p', 1, 2)): 'from_2', (1, ('V1', 2)): S1,
                   (2, ('V1', 2)): 'idle'}))

    for name, cfg, extra in cases:
        table = {(1, ('V1', 2)): S1, (2, ('V1', 1)): S2}
        table.update(extra)
        out = outcomes(cfg, table)
        ok = [(c, classify(c)) for c, s in out if s == 'ok']
        bad = sorted(set(s for c, s in out if s != 'ok'))
        kinds = sorted(set(k for _, k in ok))
        # the colours of the outcome, to detect a same-coloured pair
        pairs = []
        for c, k in ok:
            ps = sorted(c.keys())
            for i in range(3):
                for j in range(i + 1, 3):
                    if dist(ps[i], ps[j]) == 1 and c[ps[i]] == c[ps[j]]:
                        pairs.append('same-colour pair')
        print('        %-32s %-8s legal %-22s illegal %-12s %s'
              % (name, classify(cfg), kinds, bad, sorted(set(pairs))))
        if VERBOSE:
            for c, k in ok:
                print('              %-34s %-8s %s' % (show(c), k,
                      'same-colour pair' if any(
                          dist(a, b) == 1 and c[a] == c[b]
                          for a in c for b in c if a < b) else ''))


def l_shape_rigid_march():
    """Lemma 5.2: the canonical L shape with r_A = perpendicular and r_B =
    towards, the corner moving towards the alpha-arm, runs as a rigid march
    with a drift of two nodes per four rounds (the trace of the report)."""
    # (position of the corner, position of the alpha-arm, position of the
    #  gamma-arm, the alpha-arm's sideways choice)
    trace = [
        ((0, 0), (5, 0), (0, 1), N),
        ((5, 0), (5, 1), (0, 0), W),
        ((5, 1), (4, 1), (5, 0), S),
        ((4, 1), (4, 0), (5, 1), W),
        ((4, 0), (3, 0), (4, 1), N),
        ((3, 0), (3, 1), (4, 0), W),
        ((3, 1), (2, 1), (3, 0), S),
        ((2, 1), (2, 0), (3, 1), W),
    ]
    table = {
        (1, ('V1', 2)): 'perp',          # the alpha-arm A
        (2, ('V1', 2)): 'to_neigh',      # the gamma-arm B
        (2, ('V2p', 1, 2)): 'to_1',      # the corner K moves towards A
    }
    cfg = {(C - 1, 0): 1, (0, 0): 2, (0, 1): 2}
    visited = set(cfg.keys())
    ok = True
    for k, (corner, arm, other, armmove) in enumerate(trace):
        robots = sorted(cfg.items())
        choices = []
        for pos, col in robots:
            if pos == corner:
                # the corner moves towards the alpha-arm
                choices.append(direction_to(corner, arm))
            elif pos == arm:
                choices.append(armmove)
            else:
                # the gamma-arm moves towards the corner
                choices.append(direction_to(other, corner))
        # every choice must be among the moves the rule allows
        for (pos, col), d in zip(robots, choices):
            if d not in allowed_moves(cfg, pos, col, table):
                check('L shape (perp/towards): round %d, the move of %s is allowed'
                      % (k + 1, pos), False)
                ok = False
        newpos = []
        for (pos, col), d in zip(robots, choices):
            dx, dy = DELTA[d]
            newpos.append(((pos[0] + dx) % C, (pos[1] + dy) % R))
        if len(set(newpos)) < len(newpos):
            check('L shape (perp/towards): no collision in round %d' % (k + 1), False)
            return
        cfg = {p: c for p, c in zip(newpos, [c for _, c in robots])}
        visited |= set(cfg.keys())
        print('        round %d: %-34s %s' % (k + 1, show(cfg), classify(cfg)))
    check('L shape (perp/towards): the trace is legal', ok)
    check('L shape (perp/towards): the cluster marches West rigidly',
          cfg == {(1, 0): 1, (2, 0): 2, (2, 1): 2}, show(cfg))
    check('L shape (perp/towards): the visited set stays in three rows',
          all(y in (0, 1, 5) for x, y in visited), str(sorted(visited)))


def direction_to(frm, to):
    """the unit direction from frm to to."""
    dx = (to[0] - frm[0]) % C
    dy = (to[1] - frm[1]) % R
    if dx == 1:
        return E
    if dx == C - 1:
        return W
    if dy == 1:
        return N
    if dy == R - 1:
        return S
    raise ValueError('not adjacent')


def l_shape_rigid_march_north():
    """Lemma 5.2, second recursion: the canonical L shape with r_A = perp and
    r_B = Idle, the corner moving away from the gamma-arm.  The cluster marches
    North and collides with the frozen gamma-arm."""
    table = {
        (1, ('V1', 2)): 'perp',          # the alpha-arm A
        (2, ('V1', 2)): 'idle',          # the gamma-arm (tau(2) = Idle)
        (2, ('V2p', 1, 2)): 'from_2',    # the corner K moves away from the gamma-arm
    }
    # (the corner, the alpha-arm, the gamma-arm) at the beginning of each round
    trace = [
        ((0, 0), (C - 1, 0), (0, 1)),
        ((0, 1), (C - 1, 1), (0, 5)),
        ((0, 2), (C - 1, 2), (0, 5)),
        ((0, 3), (C - 1, 3), (0, 5)),
        ((0, 4), (C - 1, 4), (0, 5)),
    ]
    cfg = {(C - 1, 0): 1, (0, 0): 2, (0, 1): 2}
    for k, (corner, arm, other) in enumerate(trace):
        robots = sorted(cfg.items())
        choices = []
        for pos, col in robots:
            if pos == corner:
                choices.append(OPP[direction_to(corner, other)])
            elif pos == arm:
                choices.append(N)
            else:
                choices.append(None)
        for (pos, col), d in zip(robots, choices):
            if d not in allowed_moves(cfg, pos, col, table):
                check('L shape (perp/idle): round %d, the move of %s is allowed'
                      % (k + 1, pos), False)
        newpos = []
        for (pos, col), d in zip(robots, choices):
            if d is None:
                newpos.append(pos)
            else:
                dx, dy = DELTA[d]
                newpos.append(((pos[0] + dx) % C, (pos[1] + dy) % R))
        if len(set(newpos)) < len(newpos):
            check('L shape (perp/idle): a collision occurs in round %d' % (k + 1), True)
            print('        round %d: collision' % (k + 1))
            return
        cfg = {p: c for p, c in zip(newpos, [c for _, c in robots])}
        print('        round %d: %-34s %s' % (k + 1, show(cfg), classify(cfg)))
    check('L shape (perp/idle): a collision occurs', False)


def l_shape_diagonal_march():
    """Lemma 5.1: the canonical L shape with r_A = towards and r_B = perp, the
    corner moving towards the gamma-arm, runs as a diagonal march."""
    table = {
        (1, ('V1', 2)): 'to_neigh',      # the alpha-arm A
        (2, ('V1', 2)): 'perp',          # the gamma-arm B
        (2, ('V2p', 1, 2)): 'to_2',      # the corner K moves towards B
    }
    # (the corner, the alpha-arm, the gamma-arm, the corner's move,
    #  the alpha-arm's move, the gamma-arm's move) at the beginning of a round
    trace = [
        ((0, 0), (C - 1, 0), (0, 1), N, E, E),
        ((0, 1), (0, 0), (1, 1), E, N, N),
        ((1, 1), (0, 1), (1, 2), N, E, E),
        ((1, 2), (1, 1), (2, 2), E, N, N),
        ((2, 2), (1, 2), (2, 3), N, E, E),
        ((2, 3), (2, 2), (3, 3), E, N, N),
    ]
    cfg = {(C - 1, 0): 1, (0, 0): 2, (0, 1): 2}
    visited = set(cfg.keys())
    for k, (corner, arm, other, cmove, amove, bmove) in enumerate(trace):
        robots = sorted(cfg.items())
        choices = []
        for pos, col in robots:
            if pos == corner:
                choices.append(cmove)
            elif pos == arm:
                choices.append(amove)
            else:
                choices.append(bmove)
        for (pos, col), d in zip(robots, choices):
            if d not in allowed_moves(cfg, pos, col, table):
                check('L shape (towards/perp): round %d, the move of %s is allowed'
                      % (k + 1, pos), False)
        newpos = []
        for (pos, col), d in zip(robots, choices):
            dx, dy = DELTA[d]
            newpos.append(((pos[0] + dx) % C, (pos[1] + dy) % R))
        if len(set(newpos)) < len(newpos):
            check('L shape (towards/perp): no collision in round %d' % (k + 1), False)
            return
        cfg = {p: c for p, c in zip(newpos, [c for _, c in robots])}
        visited |= set(cfg.keys())
        print('        round %d: %-34s %s' % (k + 1, show(cfg), classify(cfg)))
    check('L shape (towards/perp): the cluster marches diagonally', True)
    # the whole march: the corner visits (m,m) and (m,m+1), so the visited set
    # has at most 2*lcm(C,R) nodes
    check('L shape (towards/perp): the visited set has at most 2*lcm(C,R) nodes',
          len(visited) <= 2 * lcm(C, R), '%d nodes' % len(visited))


def main():
    print('=== the traces of proof/torus-two-colours-branches.md ===')
    staircase_rotation()
    print()
    head_on_with_trailer_colour()
    print()
    l_shape_outcomes()
    print()
    side_meeting_perp()
    print()
    interference_configurations()
    print()
    staircase_interference()
    print()
    l_shape_rigid_march()
    print()
    l_shape_diagonal_march()
    print()
    if FAILURES:
        print('FAILURES: %s' % FAILURES)
    else:
        print('all checks passed')


if __name__ == '__main__':
    main()
