"""Luminous robots on an m x n grid, phi = 1, no chirality, towers allowed (Nagahama-Ooshita-Inoue model).
A configuration is a tuple of (row, col, colour) indexed by robot.  A robot's view is
(own colour, sorted multiset on its node, [M(N), M(E), M(S), M(W)]) with M = sorted tuple of colours
(() = empty) or 'X' (no such node).  An algorithm is a function rule(own, node, nb) -> (newcol, d) or None,
d in {0 stay, 1 N, 2 E, 3 S, 4 W} in the frame of nb.  The robot receives all 8 rotations/reflections of
its view; the adversary chooses any orientation whose view matches a rule.  `actions` returns the set of
WORLD actions (newcol, world dir) the adversary can choose from (empty set = not enabled)."""
DIRS = [(0, 0), (-1, 0), (0, 1), (1, 0), (0, -1)]
SYMS = [tuple((i + k) % 4 for i in range(4)) for k in range(4)] + \
       [tuple((k - i) % 4 for i in range(4)) for k in range(4)]

def nodes(conf):
    M = {}
    for r, c, k in conf:
        M.setdefault((r, c), []).append(k)
    return {p: tuple(sorted(v)) for p, v in M.items()}

def world_nb(M, r, c, m, n):
    out = []
    for d in range(1, 5):
        rr, cc = r + DIRS[d][0], c + DIRS[d][1]
        out.append(M.get((rr, cc), ()) if 0 <= rr < m and 0 <= cc < n else 'X')
    return out

def actions(rule, conf, i, m, n, M=None):
    M = M or nodes(conf)
    r, c, k = conf[i]
    wnb = world_nb(M, r, c, m, n)
    acts = set()
    for g in SYMS:                       # local direction j corresponds to world direction g[j]
        loc = [wnb[g[j]] for j in range(4)]
        a = rule(k, M[(r, c)], loc)
        if a is None: continue
        nk, d = a
        wd = 0 if d == 0 else g[d - 1] + 1
        if nk == k and wd == 0: continue          # null action: not enabled
        acts.add((nk, wd))
    return acts

def apply_colour(conf, i, nk):
    r, c, _ = conf[i]
    return conf[:i] + ((r, c, nk),) + conf[i + 1:]

def apply_move(conf, i, wd, m, n):
    r, c, k = conf[i]
    rr, cc = r + DIRS[wd][0], c + DIRS[wd][1]
    assert 0 <= rr < m and 0 <= cc < n, ('off grid', conf, i, wd)
    return conf[:i] + ((rr, cc, k),) + conf[i + 1:]

def sequential(rule, init, m, n, maxsteps=None, strict=True):
    """Centralised sequential run.  strict: require exactly one enabled robot with exactly one world action,
    and each action pure (recolour only, or move only).  Returns (status, steps, visited, conf, trace)."""
    conf = tuple(init); vis = {(r, c) for r, c, _ in conf}; seen = {conf}
    maxsteps = maxsteps or 20 * m * n + 100
    trace = [conf]
    for t in range(maxsteps):
        M = nodes(conf)
        en = [(i, actions(rule, conf, i, m, n, M)) for i in range(len(conf))]
        en = [(i, a) for i, a in en if a]
        if not en:
            return ('OK' if len(vis) == m * n else 'STOP'), t, vis, conf, trace
        if strict and (len(en) != 1 or len(en[0][1]) != 1):
            return 'MULTI', t, en, conf, trace
        i, acts = en[0]
        nk, wd = next(iter(acts))
        if strict and nk != conf[i][2] and wd != 0:
            return 'IMPURE', t, (i, nk, wd), conf, trace
        conf = apply_colour(conf, i, nk)
        if wd: conf = apply_move(conf, i, wd, m, n)
        vis.add(conf[i][:2])
        if conf in seen: return 'LOOP', t, None, conf, trace
        seen.add(conf); trace.append(conf)
    return 'LONG', maxsteps, vis, conf, trace

def async_check(rule, init, m, n, limit=2_000_000):
    """Exhaustive ASYNC model check.  Each robot cycles Look -> (colour change) -> Move.  A Look of a robot
    that is not enabled is a no-op and is not recorded.  A Look of an enabled robot fixes the WORLD action
    (adversary picks among all matching orientations); then the colour change (if any) and then the move
    (if any) happen as separate events, interleaved arbitrarily with other robots' events.  State =
    (conf, pending, visited).  Checks: the event graph is acyclic (so every fair execution is finite) and
    every final state (no enabled robot, nothing pending) has visited all nodes.  Returns a dict of stats."""
    k = len(init)
    full = (1 << (m * n)) - 1
    def bit(r, c): return 1 << (r * n + c)
    vis0 = 0
    for r, c, _ in init: vis0 |= bit(r, c)
    start = (tuple(init), (None,) * k, vis0)
    # iterative DFS with colouring for cycle detection
    WHITE, GREY, BLACK = 0, 1, 2
    colour = {}
    stats = dict(states=0, finals=0, bad_finals=0, cycle=False, multi_enabled_states=0, maxpending=0)
    def succs(state):
        conf, pend, vis = state
        out = []
        M = nodes(conf)
        for i in range(k):
            p = pend[i]
            if p is None:
                acts = actions(rule, conf, i, m, n, M)
                for nk, wd in acts:
                    np_ = pend[:i] + (('C', nk, wd) if nk != conf[i][2] else ('M', wd),) + pend[i + 1:]
                    out.append((conf, np_, vis))
            elif p[0] == 'C':
                _, nk, wd = p
                nc = apply_colour(conf, i, nk)
                np_ = pend[:i] + ((('M', wd) if wd else None),) + pend[i + 1:]
                out.append((nc, np_, vis))
            else:
                _, wd = p
                nc = apply_move(conf, i, wd, m, n)
                r, c, _ = nc[i]
                np_ = pend[:i] + (None,) + pend[i + 1:]
                out.append((nc, np_, vis | bit(r, c)))
        return out
    stack = [(start, iter(succs(start)))]
    colour[start] = GREY
    while stack:
        st, it = stack[-1]
        nxt = next(it, None)
        if nxt is None:
            colour[st] = BLACK; stack.pop()
            continue
        if nxt not in colour:
            colour[nxt] = GREY; stats['states'] += 1
            if stats['states'] > limit: stats['aborted'] = True; return stats
            ss = succs(nxt)
            npend = sum(1 for p in nxt[1] if p is not None)
            stats['maxpending'] = max(stats['maxpending'], npend)
            if not ss:
                stats['finals'] += 1
                if nxt[2] != full: stats['bad_finals'] += 1; stats.setdefault('bad', nxt)
            stack.append((nxt, iter(ss)))
        elif colour[nxt] == GREY:
            stats['cycle'] = True; stats.setdefault('cyc', nxt)
    return stats
