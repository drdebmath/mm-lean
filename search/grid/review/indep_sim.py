"""Independent referee simulator (does not import core.py / sim.py).

Model (Nagahama, Ooshita, Inoue, IJNC 12(1) 2022, Sec. 2.2-2.3), FSYNC, phi = 1, no common chirality:
  * view of robot r on node p in local frame f = (own colour, M(p), M(p+f(N)), M(p+f(E)), M(p+f(S)), M(p+f(W)))
    where M(q) is the multiset (sorted tuple) of colours on q, () if empty, None (= bottom) if q is outside.
  * r obtains all 8 views (one per element f of the dihedral group D4, acting on direction vectors).
  * an algorithm is a set of (guard, action) rules; if several views match a guard the scheduler picks one,
    and the action (new colour, move in the matched view's frame) is executed in that frame.
We encode an algorithm as a table  T : class-representative view -> (new colour, local dir).
The representative is chosen with OUR OWN canonical form (lexicographic MAX of repr strings), different from
core.py (which uses min of a key).  For each robot every frame f whose view equals the representative is a
legal scheduler choice; we collect the SET of physical outcomes and branch over all combinations (product over
robots), exploring all executions by DFS on (configuration, visited set).
A rule table is additionally checked for D4-equivariance when it is given as a function on arbitrary views.
"""
import itertools, sys

DIRS = {'N': (-1, 0), 'E': (0, 1), 'S': (1, 0), 'W': (0, -1)}
ORDER = ['N', 'E', 'S', 'W']
VEC = {v: k for k, v in DIRS.items()}

def d4():
    gs = []
    for k in range(4):
        for refl in (0, 1):
            def g(v, k=k, refl=refl):
                r, c = v
                if refl:
                    c = -c
                for _ in range(k):
                    r, c = c, -r          # rotate 90 deg
                return (r, c)
            gs.append(g)
    return gs
GROUP = d4()

def multisets(conf):
    M = {}
    for (r, c, col) in conf:
        M.setdefault((r, c), []).append(col)
    return {p: tuple(sorted(v)) for p, v in M.items()}

def view_in_frame(M, p, own, f, m, n):
    out = [own, M.get(p, ())]
    for d in ORDER:
        e = f(DIRS[d]); q = (p[0] + e[0], p[1] + e[1])
        out.append(None if not (0 <= q[0] < m and 0 <= q[1] < n) else M.get(q, ()))
    return tuple(out)

def canonical(views):
    return max(views, key=repr)

def outcomes(M, p, own, m, n, table):
    """set of (new colour, physical displacement) over all scheduler frame choices"""
    views = [view_in_frame(M, p, own, f, m, n) for f in GROUP]
    rep = canonical(views)
    act = table(rep)
    if act is None:
        return {(own, (0, 0))}, rep
    col, d = act
    res = set()
    for f, v in zip(GROUP, views):
        if v == rep:
            res.add((col, (0, 0) if d == 'O' else f(DIRS[d])))
    return res, rep

def explore(table, init, m, n, maxdepth=None):
    """Explore ALL executions.  Returns (status, info)."""
    maxdepth = maxdepth or 40 * m * n + 200
    start = tuple(sorted(init))
    vis0 = frozenset((r, c) for r, c, _ in start)
    stack = [(start, vis0, 0)]
    seen = {}
    branching = 0; views = set(); terminals = set(); maxt = 0
    onpath = set()
    # iterative DFS with explicit path tracking for cycle detection
    def succ(conf):
        M = multisets(conf)
        per = []
        for (r, c, col) in conf:
            o, rep = outcomes(M, (r, c), col, m, n, table)
            views.add(rep)
            per.append([(r + e[0], c + e[1], nc) for nc, e in o])
        return per
    path = []
    it_stack = []
    def push(conf, vis, t):
        per = succ(conf)
        enabled = any(len(x) != 1 or x[0] != (conf[i][0], conf[i][1], conf[i][2]) for i, x in enumerate(per))
        return per, enabled
    # recursive-free DFS
    work = [('enter', start, vis0, 0)]
    nb = 0
    while work:
        tag, conf, vis, t = work.pop()
        if tag == 'exit':
            onpath.discard((conf, vis)); continue
        key = (conf, vis)
        if key in onpath:
            return 'INFINITE-EXECUTION (cycle)', (t, conf)
        if key in seen:
            continue
        seen[key] = 1
        if t > maxdepth:
            return 'TOO-LONG', (t, conf)
        per, enabled = push(conf, vis, t)
        for (r, c, col) in [x for opts in per for x in opts]:
            if not (0 <= r < m and 0 <= c < n):
                return 'MOVE-INTO-WALL', (t, conf)
        if not enabled:
            terminals.add(conf); maxt = max(maxt, t)
            if len(vis) != m * n:
                return 'TERMINATED-UNEXPLORED', (t, conf, len(vis))
            continue
        combos = list(itertools.product(*per))
        if len(combos) > 1:
            branching += 1
        onpath.add(key)
        work.append(('exit', conf, vis, t))
        for comb in combos:
            nconf = tuple(sorted(comb))
            if nconf == conf:
                # FSYNC with an enabled robot whose every outcome is a no-op cannot happen; guard anyway
                continue
            nvis = vis | frozenset((r, c) for r, c, _ in nconf)
            work.append(('enter', nconf, nvis, t + 1))
    return 'OK', dict(branching_states=branching, terminals=len(terminals), rounds=maxt,
                      views=len(views), states=len(seen), viewset=views)

# ---------------------------------------------------------------------------------------------------------
# Rule table 1: re-implementation of rules 1-8 exactly as stated in proof/grid-three-robots.md, Sec. 4.1,
# written from the text (not from alg3c.py).  Input: a view (own, self, N, E, S, W).  Output (colour, dir)
# or None.
OPPD = {'N': 'S', 'S': 'N', 'E': 'W', 'W': 'E'}
def text_rule(v):
    own, me = v[0], v[1]
    nbr = dict(zip(ORDER, v[2:]))
    walls = [d for d in ORDER if nbr[d] is None]
    occ = [d for d in ORDER if nbr[d]]                     # non-empty, non-wall
    def having(ms):
        return [d for d in ORDER if nbr[d] == ms]
    def away_from_wall_not(x):
        c = [OPPD[w] for w in walls if OPPD[w] != x]
        return c                                            # caller checks uniqueness
    if me == ('A',) and own == 'A':
        b = having(('B',))
        if len(b) == 1:
            return ('A', b[0])                              # rule 1
        if len(occ) == 1 and nbr[occ[0]] == ('B', 'M'):     # rule 8
            c = away_from_wall_not(occ[0])
            if len(c) != 1: return ('?', 'O')
            return ('B', c[0])
        return None
    if me == ('B',) and own == 'B':
        if len(occ) == 1 and nbr[occ[0]] == ('A',):        # rule 2
            a = occ[0]
            if nbr[OPPD[a]] is None: return ('B', a)
            return ('B', OPPD[a])
        if len(occ) == 2 and sorted(nbr[d] for d in occ) == [('A',), ('M',)]:   # rule 3
            a = having(('A',))[0]; mm = having(('M',))[0]
            if mm == OPPD[a]: return ('B', mm)
            if nbr[OPPD[a]] is None: return None
            return None
        return None
    if me == ('A', 'B'):                                    # rule 4
        if len(occ) == 1 and nbr[occ[0]] == ('M',):
            mm = occ[0]
            if nbr[OPPD[mm]] is None: return None
            return ('M' if own == 'A' else 'B', OPPD[mm])
        return None
    if me == ('M',) and own == 'M':                         # rule 5
        if len(occ) == 1 and nbr[occ[0]] == ('A', 'B'):
            return ('M', occ[0])
        return None
    if me == ('B', 'M'):
        if len(occ) == 1 and nbr[occ[0]] == ('M',):        # rule 6
            if own == 'M': return ('A', 'O')
            c = away_from_wall_not(occ[0])
            if len(c) != 1: return ('?', 'O')
            return ('B', c[0])
        if len(occ) == 1 and nbr[occ[0]] == ('A',):        # rule 7
            if own == 'M': return None
            c = away_from_wall_not(occ[0])
            if len(c) != 1: return ('?', 'O')
            return ('A', c[0])
        return None
    return None

# Rule table 2: alg3c.rule itself, called through an adapter (its input format is core.key()).
def alg3c_adapter():
    sys.path.insert(0, 'search/grid')
    import alg3c
    names = ['O', 'N', 'E', 'S', 'W']
    def tab(v):
        own = v[0]
        conv = [(own,)] + [('~',) if x is None else x for x in v[1:]]
        nc, d = alg3c.rule(tuple(conv))
        if nc == own and d == 0:
            return None
        return (nc, names[d])
    return tab

def equivariance_check(rule, views):
    """for every view class seen and every g in D4: rule(g.v) must equal g.rule(v) (as physical action)."""
    bad = []
    for v in views:
        base = rule(v)
        for g in GROUP:
            # g.v : the view seen in frame f' = f o g ... implement directly: local dir d of g.v shows
            # what local dir g^{-1}(d) of v showed.  We realise it by permuting the 4 neighbour entries.
            perm = {}
            for d in ORDER:
                perm[VEC[g(DIRS[d])]] = d     # entry at local dir g(d) of g.v = entry at d of v
            gv = (v[0], v[1]) + tuple(v[2 + ORDER.index(perm[d])] for d in ORDER)
            a = rule(gv)
            exp = None if base is None else (base[0], base[1] if base[1] == 'O' else VEC[g(DIRS[base[1]])])
            if a != exp:
                bad.append((v, gv, base, a))
    return bad
