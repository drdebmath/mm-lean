"""Row 41, 12 Nov 2026: the macro adversary of `two_colour_terminate_macro.py` against
two-colour FCOM programs that may terminate and read the DISTANCE (unit known, delta = 1),
sampled at random.  A program: for each distance band (r <= 1/2, 1/2 < r <= 1, 1 < r <= 2,
r > 2) and seen colour, (new colour, lambda, terminate?).  Idle configurations are
(distance, colours, terminated) with exact Fractions; the adversary also picks the start
distance.  States are capped (CAP); a program counts as defeated when the adversary reaches
a dead end with both robots terminated apart, or a fair cycle, from some start.

Usage: python3 two_colour_terminate_bands.py [N_PROGRAMS] [SEED]
"""
import random, sys
from fractions import Fraction as Fr
import two_colour_terminate_macro as M

BANDS = [Fr(1, 2), Fr(1), Fr(2)]
STARTS = [Fr(1, 3), Fr(3, 4), Fr(3, 2), Fr(3)]
CAP = 3000


def band(r):
    for k, b in enumerate(BANDS):
        if r <= b:
            return k
    return len(BANDS)


def macros(prog, st):
    r, c0, c1, t0, t1 = st
    sub = {}
    # the macro moves at positions 0, r, with the program read at the distances that occur
    def act(own, oth, seen):
        d = abs(oth - own)
        if d == 0:
            return seen, own, False
        cc, lam, h = prog[band(d)][seen]
        if h:
            return cc, own, True
        return cc, own + lam * (oth - own), False
    save = M.act
    M.act = lambda _p, own, oth, seen: act(own, oth, seen)
    try:
        out = []
        for l, p, s, a in M.macros(None, (c0, c1, t0, t1)) if False else []:
            pass
        # positions are 0 and 1 in M.macros; rescale: run at 0, r by scaling the distances
        st01 = (c0, c1, t0, t1)
        M_pos = (Fr(0), r)
        res = []
        for l, p, s, a in macros_at(prog, st01, M_pos, act):
            d = abs(p[1] - p[0])
            res.append((l, (d,) + tuple(s), a))
        return res
    finally:
        M.act = save


def macros_at(prog, st, pos, act):
    c, t = list(st[:2]), list(st[2:])
    pos = list(pos)
    live = [i for i in (0, 1) if not t[i]]
    out = []
    if len(live) == 2:
        rr = [act(pos[i], pos[1 - i], c[1 - i]) for i in (0, 1)]
        out.append(('BOTH', (rr[0][1], rr[1][1]), (rr[0][0], rr[1][0], rr[0][2], rr[1][2]), {0, 1}))
    for i in live:
        j = 1 - i
        ci, ti, hi = act(pos[i], pos[j], c[j])
        np = list(pos); np[i] = ti
        nc = list(c); nc[i] = ci
        nt = list(t); nt[i] = hi
        out.append(('SOLO%d' % i, tuple(np), (nc[0], nc[1], nt[0], nt[1]), {i}))
    if len(live) == 2:
        for i in (0, 1):
            j = 1 - i
            ci, ti, hi = act(pos[i], pos[j], c[j])
            cj, tj, hj = act(pos[j], pos[i], c[i])
            if not hi:
                for s in M.FRACS:
                    if hj and s != 0:
                        continue
                    qj = pos[j] + s * (tj - pos[j])
                    ci2, ti2, hi2 = act(ti, qj, cj)
                    np = [None, None]; np[i] = ti2; np[j] = tj
                    nc = [None, None]; nc[i] = ci2; nc[j] = cj
                    nt = [None, None]; nt[i] = hi2; nt[j] = hj
                    out.append(('X', tuple(np), (nc[0], nc[1], nt[0], nt[1]), {0, 1}))
                ci2, ti2, hi2 = act(ti, pos[j], c[j])
                np = [None, None]; np[i] = ti2; np[j] = tj
                nc = [None, None]; nc[i] = ci2; nc[j] = cj
                nt = [None, None]; nt[i] = hi2; nt[j] = hj
                out.append(('Y', tuple(np), (nc[0], nc[1], nt[0], nt[1]), {0, 1}))
    return [(l, p, s, a) for l, p, s, a in out if p[0] != p[1]]


def check(prog):
    capped = False
    for r0 in STARTS:
        start = (r0, 0, 0, False, False)
        seen = {start}; todo = [start]; edges = {}
        while todo:
            s = todo.pop()
            edges[s] = macros(prog, s)
            for l, t, a in edges[s]:
                if t not in seen:
                    seen.add(t); todo.append(t)
            if len(seen) > CAP:
                break
        if len(seen) > CAP:
            capped = True
            continue
        for s in seen:
            if s[3] and s[4]:
                return 'defeated (dead end)'
        nodes = list(seen)
        idx = {s: k for k, s in enumerate(nodes)}
        for s in nodes:
            # reachable set from s
            reach = set(); stack = [s]
            while stack:
                u = stack.pop()
                for _, v, _ in edges.get(u, []):
                    if v not in reach:
                        reach.add(v); stack.append(v)
            if s not in reach:
                continue
            comp = [u for u in reach if s in _reach(u, edges)]
            acted = set()
            cs = set(comp)
            for u in comp:
                for _, v, a in edges.get(u, []):
                    if v in cs:
                        acted |= a
            live = {i for i in (0, 1) if not s[3 + i]}
            if live <= acted:
                return 'defeated (fair cycle)'
    return 'capped (no verdict)' if capped else 'not defeated'


_rc = {}
def _reach(u, edges):
    if u in _rc:
        return _rc[u]
    reach = set(); stack = [u]
    while stack:
        x = stack.pop()
        for _, v, _ in edges.get(x, []):
            if v not in reach:
                reach.add(v); stack.append(v)
    _rc[u] = reach
    return reach


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    rules = [(c, l, h) for c in (0, 1) for l in M.LAMBDAS for h in (False, True)]
    tally = {}
    bad = []
    for k in range(n):
        prog = [[rng.choice(rules), rng.choice(rules)] for _ in range(len(BANDS) + 1)]
        _rc.clear()
        r = check(prog)
        tally[r] = tally.get(r, 0) + 1
        if r == 'not defeated':
            bad.append(prog)
    print(tally)
    for p in bad[:5]:
        print(p)
