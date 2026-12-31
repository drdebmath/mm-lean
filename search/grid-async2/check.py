"""Exhaustive ASYNC model checker for two robots on an m x n grid.
State: (p0, c0, ph0, pend0, p1, c1, ph1, pend1); phase 0 = ready to Look, 1 = looked (decision
stored), 2 = computed (colour already changed, move pending).  Look, Compute, Move are atomic and
one robot acts per step (Bramas et al. 2024, Section 2).  A Look whose decision is null is a
self-loop.  SSYNC/FSYNC executions are special cases.

Checks: no collision, no move off the grid, well-definedness (rotation equivariance) on every
reachable view, and perpetual exploration: for every node u, no reachable fair cycle avoids u
(fair = each robot has an action, possibly a null Look, inside the strongly connected component)."""
import sys
from alg import decide, UNITS, add

PHI = 2

def rot(v):  # counter-clockwise
    return (-v[1], v[0])

def view_of(pos, cols, i, m, n):
    x, y = pos[i]
    robots, missing = {}, set()
    for dx in range(-PHI, PHI + 1):
        for dy in range(-PHI, PHI + 1):
            if abs(dx) + abs(dy) > PHI or (dx, dy) == (0, 0):
                continue
            X, Y = x + dx, y + dy
            if not (0 <= X < n and 0 <= Y < m):
                missing.add((dx, dy))
            else:
                for j in range(len(pos)):
                    if j != i and pos[j] == (X, Y):
                        robots[(dx, dy)] = cols[j]
    return (cols[i], robots, frozenset(missing))

def rot_view(v):
    me, robots, missing = v
    return (me, {rot(d): c for d, c in robots.items()}, frozenset(rot(d) for d in missing))

def equivariant(v):
    mv, nc = decide(v)
    w = v
    for _ in range(3):
        w = rot_view(w)
        mv2, nc2 = decide(w)
        mv = rot(mv) if mv else None
        if (mv2, nc2) != (mv, nc):
            return False
    return True

def explore(m, n, inits):
    seen, stack, edges = {}, [], {}
    for s in inits:
        if s not in seen:
            seen[s] = len(seen); stack.append(s)
    views_checked = set()
    while stack:
        s = stack.pop()
        pos = [s[0], s[4]]; cols = [s[1], s[5]]; ph = [s[2], s[6]]; pend = [s[3], s[7]]
        out = []
        for i in (0, 1):
            if ph[i] == 0:
                v = view_of(pos, cols, i, m, n)
                key = (v[0], tuple(sorted(v[1].items())), v[2])
                if key not in views_checked:
                    views_checked.add(key)
                    if not equivariant(v):
                        raise RuntimeError('not equivariant %r' % (v,))
                mv, nc = decide(v)
                if mv is None and nc == cols[i]:
                    out.append((i, s)); continue          # null cycle
                nph, npend = 1, (mv, nc)
                npos, ncol = pos[:], cols[:]
            elif ph[i] == 1:
                mv, nc = pend[i]
                npos, ncol = pos[:], cols[:]; ncol[i] = nc
                nph, npend = 2, (mv, nc)
            else:
                mv, nc = pend[i]
                npos, ncol = pos[:], cols[:]
                if mv is not None:
                    p = add(pos[i], mv)
                    if not (0 <= p[0] < n and 0 <= p[1] < m):
                        raise RuntimeError('moves off grid %r' % (s,))
                    if p == pos[1 - i]:
                        raise RuntimeError('collision %r' % (s,))
                    npos[i] = p
                nph, npend = 0, None
            nphs = ph[:]; nphs[i] = nph; npends = pend[:]; npends[i] = npend
            t = (npos[0], ncol[0], nphs[0], npends[0], npos[1], ncol[1], nphs[1], npends[1])
            out.append((i, t))
            if t not in seen:
                seen[t] = len(seen); stack.append(t)
        edges[s] = out
    return seen, edges

def sccs(nodes, succ):
    index, low, onst, st, res, idx = {}, {}, set(), [], [], [0]
    for root in nodes:
        if root in index: continue
        work = [(root, iter(succ(root)))]
        index[root] = low[root] = idx[0]; idx[0] += 1; st.append(root); onst.add(root)
        while work:
            v, it = work[-1]
            nxt = next(it, None)
            if nxt is not None:
                if nxt not in index:
                    index[nxt] = low[nxt] = idx[0]; idx[0] += 1; st.append(nxt); onst.add(nxt)
                    work.append((nxt, iter(succ(nxt))))
                elif nxt in onst:
                    low[v] = min(low[v], index[nxt])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    comp = []
                    while True:
                        w = st.pop(); onst.discard(w); comp.append(w)
                        if w == v: break
                    res.append(comp)
    return res

def check_grid(m, n, inits):
    seen, edges = explore(m, n, inits)
    bad = []
    for X in range(n):
        for Y in range(m):
            u = (X, Y)
            ok = lambda s: s[0] != u and s[4] != u
            nodes = [s for s in seen if ok(s)]
            succ = lambda s: [t for (_, t) in edges[s] if ok(t)]
            for comp in sccs(nodes, succ):
                cs = set(comp)
                robots = set()
                for s in comp:
                    for i, t in edges[s]:
                        if t in cs: robots.add(i)
                if robots == {0, 1}:
                    bad.append(u); break
    return len(seen), bad

def initial_states(m, n):
    """Locally defined starts: follower F adjacent to a leader of colour L or R, anywhere."""
    res = []
    for X in range(n):
        for Y in range(m):
            for d in UNITS:
                q = add((X, Y), d)
                if 0 <= q[0] < n and 0 <= q[1] < m:
                    for c in 'LR':
                        res.append(((X, Y), 'F', 0, None, q, c, 0, None))
    return res

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for m in range(lo, hi + 1):
        for n in range(lo, hi + 1):
            try:
                ns, bad = check_grid(m, n, initial_states(m, n))
                print(m, n, 'states', ns, 'OK' if not bad else 'UNVISITED-ON-FAIR-CYCLE %s' % bad[:5], flush=True)
            except RuntimeError as e:
                print(m, n, 'ERROR', str(e)[:200], flush=True)
