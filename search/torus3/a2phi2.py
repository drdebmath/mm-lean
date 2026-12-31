"""A2 (Darwich et al., 3 robots, 3 colours) run in the phi=2 torus model of
Assemble/LuminousTorus.lean: 12 slots, opacity, frames = 8 symmetries (or 4 rotations).
The rule reads only the four neighbour slots.  Exhaustive over the adversary's frame choices.
Colours: F=0, B=1, L=2."""
import itertools, sys
F, B, L = 0, 1, 2
def act(g, o):
    x, y = o
    return [(x, y), (-y, x), (-x, -y), (y, -x), (-x, y), (-y, -x), (x, -y), (y, x)][g]
INV = [0, 3, 2, 1, 4, 5, 6, 7]
SLOT = [(1,0),(0,1),(-1,0),(0,-1),(2,0),(0,2),(-2,0),(0,-2),(1,1),(-1,1),(-1,-1),(1,-1)]
E, N, W, S = (1,0),(0,1),(-1,0),(0,-1)
RULE_FRAMES = list(range(8))   # the frames the rule searches (rotations only for a chiral rule)
# A2 rules in global orientation: (own, {offset: colour}) -> (move, newcolour)
A2 = [
 (F, {N: F}, E, L), (F, {N: B, S: F}, S, L), (B, {S: F}, S, B),
 (L, {E: L}, W, L), (L, {N: B, W: L}, W, F), (B, {S: L}, (0,0), B),
 (L, {E: F}, W, L), (F, {W: L}, W, F), (L, {E: F, N: B}, S, F), (B, {}, (0,0), B)]
def rule_offset(own, vis):
    """vis: dict offset->colour of the 4 neighbours (frame of the view).  Returns (move, newcol)."""
    for h in RULE_FRAMES:
        tv = {act(h, o): c for o, c in vis.items()}
        for (ro, rv, m, nc) in A2:
            if ro == own and rv == tv:
                return act(INV[h], m), nc
    return (0, 0), own
def neigh(conf, C, R, p):
    """world neighbourhood: offset -> 'H' (hidden) or colour or None"""
    occ = {q: c for q, c in conf}
    def at(o):
        return occ.get(((p[0]+o[0]) % C, (p[1]+o[1]) % R))
    N = {}
    for o in SLOT:
        far = (abs(o[0]) == 2 or abs(o[1]) == 2)
        if far and at((o[0]//2, o[1]//2)) is not None:
            N[o] = 'H'
        else:
            N[o] = at(o)
    return N
def key(c):
    return (2, 0) if c == 'H' else ((1, c) if c is not None else (0, 0))
def moves(conf, C, R, i, frames):
    p, col = conf[i]
    Nw = neigh(conf, C, R, p)
    views = {g: tuple(key(Nw[act(g, s)]) for s in SLOT) for g in frames}
    mn = min(views.values())
    gs = [g for g in frames if views[g] == mn]
    vis = {}
    g0 = gs[0]
    for k, s in enumerate(SLOT[:4]):
        c = Nw[act(g0, s)]
        if c is not None and c != 'H':
            vis[s] = c
    m, nc = rule_offset(col, vis)
    pat = (col, tuple(Nw[o] for o in SLOT))
    return {(act(g, m), nc) for g in gs}, pat
def succs(conf, C, R, frames, pats):
    opts = []
    for i in range(len(conf)):
        ms, pat = moves(conf, C, R, i, frames)
        pats.setdefault(pat, set()).update(ms)
        opts.append(ms)
    out = []
    for ch in itertools.product(*opts):
        new = tuple((((conf[i][0][0]+ch[i][0][0]) % C, (conf[i][0][1]+ch[i][0][1]) % R), ch[i][1]) for i in range(len(conf)))
        poss = [q for q, _ in new]
        if len(set(poss)) < len(poss): return None, 'collision'
        for i in range(len(conf)):
            for j in range(len(conf)):
                if i != j and new[i][0] == conf[j][0] and new[j][0] == conf[i][0]:
                    return None, 'swap'
        out.append(new)
    return out, None
def check(C, R, frames, pats):
    start = ((( 0, 0), F), ((0, 1), F), ((0, 2), B))
    seen = {start}; stack = [start]; edges = {}
    while stack:
        c = stack.pop()
        out, err = succs(c, C, R, frames, pats)
        if err: return err
        edges[c] = out
        for d in out:
            if d not in seen: seen.add(d); stack.append(d)
    # perpetual: for every node v, the graph restricted to configs not occupying v is acyclic
    for v in itertools.product(range(C), range(R)):
        sub = [c for c in seen if all(q != v for q, _ in c)]
        subs = set(sub)
        # cycle detection
        state = {}
        def dfs(u):
            stk = [(u, iter([d for d in edges[u] if d in subs]))]
            state[u] = 1
            while stk:
                x, it = stk[-1]
                nxt = next(it, None)
                if nxt is None:
                    state[x] = 2; stk.pop(); continue
                if state.get(nxt) == 1: return True
                if nxt not in state:
                    state[nxt] = 1; stk.append((nxt, iter([d for d in edges[nxt] if d in subs])))
            return False
        for u in sub:
            if u not in state and dfs(u): return 'misses %s' % (v,)
    return 'ok %d' % len(seen)
if __name__ == '__main__':
    for name, frames in [('all', list(range(8))), ('rot', [0,1,2,3])]:
        pats = {}
        for C in range(7, 13):
            print(name, C, [check(C, R, frames, pats) for R in range(7, 13)])
        print(name, 'patterns', len(pats))
        if name == 'all':
            for (own, cells), ms in sorted(pats.items(), key=str):
                print(own, cells, sorted(ms))
