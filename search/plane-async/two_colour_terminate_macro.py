"""Row 41 (gathering, `two-fcom`), 12 Nov 2026: an ASYNC adversary built from MACRO MOVES
against two-colour FCOM programs that may terminate.  Exact Fractions, 1-D.

Every macro move starts and ends with both robots idle (no pending snapshot), so it is a
finite piece of an event run of `Assemble/PlaneEventModel.lean` (termination as in
`PlaneEventAdmitted`: a terminating Compute does not move, the robot has no later event):

* BOTH       -- both Look, both Compute, both Arrive (an SSYNC round with both robots);
* SOLO i     -- robot i Looks, Computes, Arrives;
* X(i, s)    -- both Look and Compute; robot j is seen at the fraction s of its move
                (progress event) while robot i, already arrived, Looks, Computes and Arrives;
                then j Arrives;
* Y(i)       -- both Look; i Computes and Arrives, Looks again (j has not computed: i sees
                j's old position and OLD colour), Computes, Arrives; then j Computes on its
                stale snapshot and Arrives.

The adversary never lets the two robots stand on the same point at the end of a macro
move.  A run of macro moves is fair when every robot that has not terminated computes
infinitely often.  Colour-only ("L") programs are invariant under translation and
scaling, so an idle configuration is (colour 0, colour 1, terminated 0, terminated 1), at
the normalised positions 0 and 1: the macro graph has at most 16 nodes.  The adversary
wins iff from (0, 0, live, live) it reaches a dead end with both robots terminated apart,
or a fair cycle.

Programs: for the seen colour b, (new colour, lambda, terminate?), target
own + lambda (other - own); `Keep` is not routed in `two-fcom`.

Usage: python3 two_colour_terminate_macro.py [--show N]
"""
from fractions import Fraction as Fr
from itertools import product
import sys

LAMBDAS = [Fr(x) for x in ('-1', '-1/2', '0', '1/4', '1/2', '3/4', '1', '3/2', '2')]
FRACS = [Fr(0), Fr(1, 2), Fr(3, 4)]


def act(prog, own, oth, seen):
    """(new colour, target, terminated?) of a robot at `own` seeing `seen` at `oth`."""
    c, lam, h = prog[seen]
    if h:
        return c, own, True
    return c, own + lam * (oth - own), False


def normalise(p0, p1):
    return p0 != p1


def macros(prog, st):
    """Successors of the idle configuration st = (c0, c1, t0, t1) at positions 0, 1.
    Yields (label, (positions), new state, robots that computed)."""
    c, t = list(st[:2]), list(st[2:])
    pos = [Fr(0), Fr(1)]
    live = [i for i in (0, 1) if not t[i]]
    out = []
    # BOTH
    if len(live) == 2:
        r = [act(prog, pos[i], pos[1 - i], c[1 - i]) for i in (0, 1)]
        out.append(('BOTH', (r[0][1], r[1][1]), (r[0][0], r[1][0], r[0][2], r[1][2]), {0, 1}))
    # SOLO
    for i in live:
        j = 1 - i
        ci, ti, hi = act(prog, pos[i], pos[j], c[j])
        np = list(pos); np[i] = ti
        nc = list(c); nc[i] = ci
        nt = list(t); nt[i] = hi
        out.append(('SOLO%d' % i, tuple(np), (nc[0], nc[1], nt[0], nt[1]), {i}))
    if len(live) == 2:
        for i in (0, 1):
            j = 1 - i
            ci, ti, hi = act(prog, pos[i], pos[j], c[j])
            cj, tj, hj = act(prog, pos[j], pos[i], c[i])
            # X(i, s): both committed; i arrived and re-acts while j is at the fraction s
            if not hi:
                for s in FRACS:
                    if hj and s != 0:
                        continue
                    qj = pos[j] + s * (tj - pos[j])
                    ci2, ti2, hi2 = act(prog, ti, qj, cj)
                    np = [None, None]; np[i] = ti2; np[j] = tj
                    nc = [None, None]; nc[i] = ci2; nc[j] = cj
                    nt = [None, None]; nt[i] = hi2; nt[j] = hj
                    out.append(('X%d,%s' % (i, s), tuple(np), (nc[0], nc[1], nt[0], nt[1]),
                                {0, 1}))
            # Y(i): i acts, re-looks before j computes (sees j's old colour), acts; then j
            # computes on its stale snapshot
            if not hi:
                ci2, ti2, hi2 = act(prog, ti, pos[j], c[j])
                np = [None, None]; np[i] = ti2; np[j] = tj
                nc = [None, None]; nc[i] = ci2; nc[j] = cj
                nt = [None, None]; nt[i] = hi2; nt[j] = hj
                out.append(('Y%d' % i, tuple(np), (nc[0], nc[1], nt[0], nt[1]), {0, 1}))
    # keep only the moves that end apart
    return [(l, p, s, a) for l, p, s, a in out if p[0] != p[1]]


def check(prog):
    """True (adversary wins) with a witness, or False."""
    start = (0, 0, False, False)
    seen = {start}; todo = [start]; edges = {}
    while todo:
        s = todo.pop()
        edges[s] = macros(prog, s)
        for l, p, t, a in edges[s]:
            if t not in seen:
                seen.add(t); todo.append(t)
    for s in seen:
        if s[2] and s[3]:
            return True, ('dead end, both terminated apart', s)
    # fair cycle: an SCC containing, for each robot live in it, a macro in which it computes
    nodes = list(seen)
    reach = {s: set() for s in nodes}
    for s in nodes:
        stack = [s]
        while stack:
            u = stack.pop()
            for _, _, v, _ in edges[u]:
                if v not in reach[s]:
                    reach[s].add(v); stack.append(v)
    for s in nodes:
        if s not in reach[s]:
            continue
        comp = {u for u in nodes if u in reach[s] and s in reach[u]}
        acted = set()
        for u in comp:
            for l, _, v, a in edges[u]:
                if v in comp:
                    acted |= a
        live = {i for i in (0, 1) if not s[2 + i]}
        if live <= acted:
            return True, ('fair cycle', sorted(comp))
    return False, None


def programs():
    rules = list(product((0, 1), LAMBDAS, (False, True)))
    for a in rules:
        for b in rules:
            yield (a, b)


if __name__ == '__main__':
    progs = list(programs())
    if '--show' in sys.argv:
        n = int(sys.argv[sys.argv.index('--show') + 1])
        print(n, progs[n], check(progs[n]))
        sys.exit()
    lose = [(n, p) for n, p in enumerate(progs) if not check(p)[0]]
    print('programs:', len(progs), 'not defeated by the macro adversary:', len(lose))
    for n, p in lose[:60]:
        print(n, p)
