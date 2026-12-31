"""Row 41 (gathering, `two-fcom`, 12 Nov 2026): can a TWO-colour FCOM program that may
TERMINATE solve rendezvous in our ASYNC event model?

Exhaustive search over the colour-only ("L") programs, exact Fractions, 1-D (two robots,
mirror frames: a robot reads the distance and the colour of the other robot only).
A program: for the seen colour b in {0, 1}
  * at distance d > 0: (new colour, lambda in LAMBDAS, terminate?) -- target own + lambda (oth - own)
  * at distance 0:     (new colour, terminate?)                      -- stays
`Keep` is not routed in `two-fcom`, so every Compute writes a colour.
Event model (as `Assemble/PlaneEventModel.lean`, termination as `PlaneEventAdmitted`):
Look (snapshot), Compute (colour visible at once, target fixed; a terminating Compute does
not move and the robot has no later event), one progress event per move (robot seen at the
midpoint of what remains), Arrive.  Rigid moves (the adversary is weaker than in the
non-rigid row 41, so a program that fails here fails there).

L-programs are invariant under translation and scaling, so states are normalised (robot 0 at
0, largest coordinate 1 in absolute value, sign so that the first nonzero coordinate is
positive); the normalised graph is finite.  The adversary wins on a program iff the graph
reachable from (0, 1, both colour 0) has a fair SCC (every non-terminated robot arrives in
it) containing a non-gathered state, or a dead end (no event) that is not gathered.

Usage: python3 two_colour_terminate.py            # all programs, prints the survivors
       python3 two_colour_terminate.py --show N   # the bad run of program N
"""
from fractions import Fraction as Fr
from itertools import product
import sys
sys.setrecursionlimit(100000)

LAMBDAS = [Fr(0), Fr(1, 2), Fr(1), Fr(-1), Fr(2)]
MAXS = 20000


def norm(pos, ph):
    pts = [pos[0], pos[1]]
    for f in ph:
        if f[0] == 'looked':
            pts += [f[1], f[2]]
        elif f[0] == 'moving':
            pts += [f[1]]
    o = pos[0]
    sh = [p - o for p in pts]
    m = max(abs(p) for p in sh)
    if m == 0:
        s = Fr(1)
    else:
        s = m
        first = next(p for p in sh if p != 0)
        if first < 0:
            s = -m
    f = lambda p: (p - o) / s
    nph = []
    for x in ph:
        if x[0] == 'looked':
            nph.append(('looked', f(x[1]), f(x[2]), x[3]))
        elif x[0] == 'moving':
            nph.append(('moving', f(x[1]), x[2]))
        else:
            nph.append(x)
    return (f(pos[0]), f(pos[1])), tuple(nph)


def succ(st, prog):
    pos, col, ph, term = st
    far, zero = prog
    out = []
    for i in (0, 1):
        if term[i]:
            continue
        j = 1 - i
        f = ph[i]
        if f[0] == 'idle':
            nph = list(ph); nph[i] = ('looked', pos[i], pos[j], col[j])
            out.append((('look', i), (pos, col, tuple(nph), term)))
        elif f[0] == 'looked':
            _, own, oth, oc = f
            ncol = list(col)
            nterm = list(term)
            if own == oth:
                c, h = zero[oc]
                tgt = own
            else:
                c, lam, h = far[oc]
                tgt = own + lam * (oth - own)
            ncol[i] = c
            nph = list(ph)
            if h:
                nterm[i] = True
                nph[i] = ('done',)
            else:
                nph[i] = ('moving', tgt, 0)
            out.append((('compute', i), (pos, tuple(ncol), tuple(nph), tuple(nterm))))
        elif f[0] == 'moving':
            _, tgt, pr = f
            if pr == 0 and tgt != pos[i]:
                q = (pos[i] + tgt) / 2
                npos = list(pos); npos[i] = q
                nph = list(ph); nph[i] = ('moving', tgt, 1)
                out.append((('progress', i), (tuple(npos), col, tuple(nph), term)))
            npos = list(pos); npos[i] = tgt
            nph = list(ph); nph[i] = ('idle',)
            out.append((('arrive', i), (tuple(npos), col, tuple(nph), term)))
    res = []
    for e, (p, c, h, t) in out:
        p2, h2 = norm(p, h)
        res.append((e, (p2, c, h2, t)))
    return res


def tarjan(n, adj):
    index = [None] * n; low = [0] * n; on = [False] * n; st = []; comp = [None] * n
    cnt = [0]; nc = [0]
    for s in range(n):
        if index[s] is not None:
            continue
        work = [(s, 0)]
        index[s] = low[s] = cnt[0]; cnt[0] += 1; st.append(s); on[s] = True
        while work:
            v, k = work[-1]
            if k < len(adj[v]):
                work[-1] = (v, k + 1)
                w = adj[v][k][1]
                if index[w] is None:
                    index[w] = low[w] = cnt[0]; cnt[0] += 1; st.append(w); on[w] = True
                    work.append((w, 0))
                elif on[w]:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    while True:
                        w = st.pop(); on[w] = False; comp[w] = nc[0]
                        if w == v:
                            break
                    nc[0] += 1
    return comp


def check(prog):
    s0 = ((Fr(0), Fr(1)), (0, 0), (('idle',), ('idle',)), (False, False))
    idx = {s0: 0}; states = [s0]; adj = []; parent = {0: None}
    i = 0
    while i < len(states):
        es = []
        for e, t in succ(states[i], prog):
            if t not in idx:
                idx[t] = len(states); states.append(t); parent[idx[t]] = (i, e)
            es.append((e, idx[t]))
        adj.append(es); i += 1
        if len(states) > MAXS:
            return 'CAP', None
    comp = tarjan(len(states), adj)
    arr = {}; size = {}
    for v, es in enumerate(adj):
        size[comp[v]] = size.get(comp[v], 0) + 1
        for e, w in es:
            if comp[w] == comp[v] and e[0] == 'arrive':
                arr.setdefault(comp[v], set()).add(e[1])
    for v, s in enumerate(states):
        apart = s[0][0] != s[0][1]
        live = {k for k in (0, 1) if not s[3][k]}
        if not adj[v] and apart:
            return 'dead end apart', (v, states, parent)
        selfloop = any(w == v for _, w in adj[v])
        if apart and live and (size[comp[v]] > 1 or selfloop) and arr.get(comp[v], set()) >= live:
            return 'fair cycle apart', (v, states, parent)
    return 'OK (%d states)' % len(states), None


def programs():
    rules = list(product((0, 1), LAMBDAS, (False, True)))
    zrules = list(product((0, 1), (False, True)))
    for a in rules:
        for b in rules:
            for za in zrules:
                for zb in zrules:
                    yield ((a, b), (za, zb))


if __name__ == '__main__':
    progs = list(programs())
    if '--show' in sys.argv:
        n = int(sys.argv[sys.argv.index('--show') + 1])
        r, info = check(progs[n])
        print(n, progs[n], r)
        if info:
            v, states, parent = info
            path = []
            while parent[v] is not None:
                u, e = parent[v]; path.append((e, states[v])); v = u
            for e, s in reversed(path):
                print(e, s)
        sys.exit()
    surv = []; caps = 0
    for n, p in enumerate(progs):
        r, _ = check(p)
        if r == 'CAP':
            caps += 1
        elif r.startswith('OK'):
            surv.append((n, p, r))
    print('programs:', len(progs), 'capped:', caps, 'survivors:', len(surv))
    for s in surv[:40]:
        print(s)
