"""Lazy synthesis of 3-robot, 2-colour, phi=1 perpetual torus exploration
algorithms without chirality (self-inconsistent robots), FSYNC, exclusive.

Model (Darwich et al., TCS 2023):
  * view = own colour + state of the 4 neighbours (0 empty, 1/2 colour);
  * each round, for each robot, the adversary applies an arbitrary element of
    D4 (rotations+reflections) to the view; the rule T is a function of the
    transformed view.  WLOG T is D4-equivariant (defined on orbit
    representatives); the adversary then picks the global move among the
    Stab(view)-orbit of the representative's move.
  * exclusive: no two robots on one node, no swap along an edge; any
    adversary choice violating this kills the candidate algorithm.
  * perpetual exploration: every infinite execution visits every node
    infinitely often <=> for every node v, the reachable state graph
    restricted to states not occupying v is acyclic.
Directions: 0=E,1=N,2=W,3=S.
"""
import itertools, sys, time

DIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
import os
CHIRAL = os.environ.get('CHIRAL') == '1'
G = [(k, r) for r in ((0,) if CHIRAL else (0, 1)) for k in range(4)]  # D4 (or C4 with chirality)
NCOL = int(os.environ.get('NCOL', '2'))          # number of colours (default 2)
SWAP_OK = os.environ.get('SWAP_OK') == '1'       # allow swaps (non-exclusive algorithms)
COLS = tuple(range(1, NCOL + 1))


def gapp(g, d):
    k, r = g
    return (d + k) % 4 if not r else (k - d) % 4


def ginv(g, d):
    for e in range(4):
        if gapp(g, e) == d:
            return e


def tview(g, v):
    own, nb = v[0], v[1:]
    new = [0] * 4
    for d in range(4):
        new[gapp(g, d)] = nb[d]
    return (own,) + tuple(new)


ALLV = [(o,) + nb for o in COLS for nb in itertools.product((0,) + COLS, repeat=4)
        if sum(1 for x in nb if x) <= 2]
CANON = {}      # view -> (rep, list of g with g(v)=rep)
for v in ALLV:
    imgs = [(tview(g, v), g) for g in G]
    rep = min(t for t, _ in imgs)
    CANON[v] = (rep, [g for t, g in imgs if t == rep])
REPS = sorted(set(r for r, _ in CANON.values()))


def choices(rep):
    """Possible actions of a representative view: (move or None, colour)."""
    stab = CANON[rep][1]   # g with g(rep)=rep
    seen, moves = set(), [None]
    for d in range(4):
        if d in seen:
            continue
        orb = {gapp(g, d) for g in stab}
        seen |= orb
        moves.append(d)
    return [(m, c) for m in moves for c in COLS]


CH = {r: choices(r) for r in REPS}


def options(v, act):
    """Global (move,colour) options for a robot with real view v."""
    m, c = act
    if m is None:
        return [(None, c)]
    gs = CANON[v][1]
    return sorted({(ginv(g, m), c) for g in gs})


class Torus:
    def __init__(self, C, R):
        self.C, self.R = C, R
        self.nbr = [[((x + dx) % C) + ((y + dy) % R) * C for dx, dy in DIRS]
                    for y in range(R) for x in range(C)]

    def views(self, s):
        occ = {p: c for p, c in s}
        return [(c,) + tuple(occ.get(q, 0) for q in self.nbr[p]) for p, c in s]

    def succ(self, s, rules):
        """Return list of successors, or None if exclusivity can be violated,
        or ('undef', rep)."""
        vs = self.views(s)
        opts = []
        for (p, c), v in zip(s, vs):
            rep = CANON[v][0]
            if rep not in rules:
                return ('undef', rep)
            o = []
            for m, nc in options(v, rules[rep]):
                o.append((p if m is None else self.nbr[p][m], nc))
            opts.append(o)
        out = set()
        for combo in itertools.product(*opts):
            dests = [d for d, _ in combo]
            if len(set(dests)) < 3:
                return None
            for i in range(3 if not SWAP_OK else 0):
                for j in range(3):
                    if i != j and dests[i] == s[j][0] and dests[j] == s[i][0]:
                        return None
            out.add(tuple(sorted(combo)))
        return list(out)


def check_explore(tor, init, rules, cap=200000):
    """Full check on one torus. Returns (ok, reason)."""
    seen = {init}
    stack = [init]
    succ = {}
    while stack:
        s = stack.pop()
        r = tor.succ(s, rules)
        if r is None:
            return False, 'collision'
        if isinstance(r, tuple):
            return False, 'undef'
        succ[s] = r
        for t in r:
            if t not in seen:
                seen.add(t)
                stack.append(t)
                if len(seen) > cap:
                    return False, 'cap'
    N = tor.C * tor.R
    for v in range(N):
        nodes = [s for s in seen if all(p != v for p, _ in s)]
        if has_cycle(nodes, succ):
            return False, 'unvisited %d' % v
    return True, len(seen)


def has_cycle(nodes, succ):
    ns = set(nodes)
    indeg = {s: 0 for s in ns}
    for s in ns:
        for t in succ[s]:
            if t in ns:
                indeg[t] += 1
    q = [s for s in ns if indeg[s] == 0]
    cnt = 0
    while q:
        s = q.pop()
        cnt += 1
        for t in succ[s]:
            if t in ns:
                indeg[t] -= 1
                if indeg[t] == 0:
                    q.append(t)
    return cnt < len(ns)


class Search:
    def __init__(self, tori, cap=4000, verify=()):
        self.tori, self.cap, self.verify = tori, cap, verify
        self.nodes = 0
        self.sols = []

    def bad_cycle(self, ti, s, t, succ):
        """Edge s->t just added; if t reaches s through expanded states, check
        the coverage of the found cycle. True if it misses a node."""
        tor = self.tori[ti]
        prev = {t: None}
        q = [t]
        found = (t == s)
        while q and not found:
            nq = []
            for u in q:
                for w in succ.get((ti, u), ()):
                    if w not in prev:
                        prev[w] = u
                        if w == s:
                            found = True
                            break
                        nq.append(w)
                if found:
                    break
            q = nq
        if not found:
            return False
        cov = set()
        u = s
        while u is not None:
            cov.update(p for p, _ in u)
            u = prev[u]
        return len(cov) < tor.C * tor.R

    def run(self, inits, rules, seen, stack, succ, maxsols=1):
        self.nodes += 1
        if self.nodes % 20000 == 0:
            print('  ..nodes', self.nodes, len(rules), flush=True)
        while stack:
            ti, s = stack.pop()
            if (ti, s) in succ:
                continue
            r = self.tori[ti].succ(s, rules)
            if r is None:
                return False
            if isinstance(r, tuple):
                rep = r[1]
                for act in CH[rep]:
                    rules[rep] = act
                    if self.run(inits, rules, set(seen), stack + [(ti, s)], dict(succ), maxsols):
                        return True
                    del rules[rep]
                return False
            succ[(ti, s)] = r
            for t in r:
                if (ti, t) not in seen:
                    seen.add((ti, t))
                    if len(seen) > self.cap:
                        self.caphits = getattr(self, 'caphits', 0) + 1
                        return False
                    stack.append((ti, t))
                elif self.bad_cycle(ti, s, t, succ):
                    return False
        for ti, tor in enumerate(self.tori):
            ok, why = check_explore(tor, inits[ti], rules)
            if not ok:
                return False
        for tor, ini in self.verify:
            ok, why = check_explore(tor, ini(tor), rules)
            if not ok:
                self.vfail = getattr(self, 'vfail', 0) + 1
                return False
        self.sols.append(dict(rules))
        return len(self.sols) >= maxsols


def place(tor, shape):
    """shape: list of (x,y,c) small coords -> state on torus."""
    return tuple(sorted(((x % tor.C) + (y % tor.R) * tor.C, c) for x, y, c in shape))


def init_shapes(box=3):
    """All 3-robot coloured shapes in a box x box square, up to translation,
    D4 and colour ... (colours are NOT symmetric, so no colour swap)."""
    cells = [(x, y) for x in range(box) for y in range(box)]
    out, seenk = [], set()
    def norm(sh):
        best = None
        for g in G:
            pts = []
            for x, y, c in sh:
                # apply g to vector (x,y)
                k, r = g
                X, Y = (x, -y) if r else (x, y)
                for _ in range(k):
                    X, Y = -Y, X
                pts.append((X, Y, c))
            mx = min(p[0] for p in pts); my = min(p[1] for p in pts)
            key = tuple(sorted((X - mx, Y - my, c) for X, Y, c in pts))
            if best is None or key < best:
                best = key
        return best
    for trio in itertools.combinations(cells, 3):
        for cols in itertools.product((1, 2), repeat=3):
            sh = [(x, y, c) for (x, y), c in zip(trio, cols)]
            k = norm(sh)
            if k not in seenk:
                seenk.add(k)
                out.append(list(k))
    return out
