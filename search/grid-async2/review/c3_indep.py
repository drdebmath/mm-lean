"""Independent re-implementation (referee) of algorithm C_3 from the TEXT of
proof/grid-two-luminous-async.md Section 4.1, and an independent ASYNC model checker.

Differences from the authors' check.py, on purpose:
 * directions are complex numbers (1j = quarter turn counter-clockwise);
 * the robot's local frame is chosen by the adversary at EVERY Look (all 4 rotations are
   branched on, not asserted equal), so non-equivariance would show up as extra behaviour;
 * a pending snapshot (not the decision) is stored; the decision is computed at Compute;
 * null cycles are real Look/Compute/Move transitions (no self-loops);
 * colour-change timing is a parameter: 'compute' (end of Compute, as in [B24]),
   'move' (colour changes together with the move), 'look' (Look+Compute merged).
 * a fair cycle = SCC (of the graph restricted to states avoiding u) containing
   transitions of both robots.
"""
import sys
LEFT, RIGHT = 1j, -1j

def side(c, g):
    return g * (LEFT if c == 'L' else RIGHT)

def other(c):
    return {'L': 'R', 'R': 'L'}[c]

def local_decide(col, robots, exists):
    """col: own colour; robots: dict offset->colour (offsets as complex, local frame);
    exists(v): whether the node at local offset v exists (|v|_1 <= 2).
    Returns (move or None, new colour)."""
    if len(robots) != 1:
        return None, col
    (d, oc), = robots.items()
    dist = abs(d.real) + abs(d.imag)
    if col in 'LR':
        if oc != 'F' or dist != 1:
            return None, col
        g = -d
        s = side(col, g)
        if not exists(-s):
            return s, other(col)          # P
        if exists(g):
            return g, col                 # S
        if exists(s):
            return s, col                 # T
        return -s, other(col)             # C
    # follower
    if oc not in 'LR' or dist != 2:
        return None, col
    if d.real == 0 or d.imag == 0:
        return d / 2, col                 # straight
    a, b = complex(d.real, 0), complex(0, d.imag)
    k = oc
    cands = set()
    for g, o in ((a, b), (b, a)):
        if side(k, g) == o and not exists(2 * g):
            cands.add(g)
        if side(other(k), g) == o and not exists(-o):
            cands.add(g)
    if len(cands) == 1:
        return cands.pop(), col
    if len(cands) > 1:
        raise RuntimeError('ambiguous follower view')
    return None, col

ROT = [1, 1j, -1, -1j]

def global_decisions(pos, cols, i, W, H):
    """All global decisions robot i can take, over the adversary's 4 frame choices."""
    p = pos[i]
    res = set()
    for r in ROT:  # local = global * r
        robots = {}
        for j in range(len(pos)):
            if j != i and abs((pos[j] - p).real) + abs((pos[j] - p).imag) <= 2:
                robots[(pos[j] - p) * r] = cols[j]
        def exists(v, r=r):
            q = p + v / r
            return 0 <= q.real < W and 0 <= q.imag < H
        mv, nc = local_decide(cols[i], robots, exists)
        res.add((None if mv is None else mv / r, nc))
    return res

def check(W, H, timing='compute'):
    starts = []
    for x in range(W):
        for y in range(H):
            f = complex(x, y)
            for u in ROT:
                q = f + u
                if 0 <= q.real < W and 0 <= q.imag < H:
                    for c in 'LR':
                        starts.append(((f, q), ('F', c), (0, 0), (None, None)))
    seen = {}
    order = []
    stack = list(starts)
    for s in starts: seen[s] = None
    edges = {}
    nondet = 0
    while stack:
        s = stack.pop(); order.append(s)
        pos, cols, ph, pend = s
        out = []
        for i in (0, 1):
            P, C, PH, PE = list(pos), list(cols), list(ph), list(pend)
            succs = []
            if PH[i] == 0:          # Look: store snapshot-derived decision set
                decs = global_decisions(pos, cols, i, W, H)
                if len(decs) > 1: nondet += 1
                for dec in decs:
                    PH2, PE2, C2 = list(PH), list(PE), list(C)
                    if timing == 'look':
                        C2[i] = dec[1]; PH2[i] = 2
                    else:
                        PH2[i] = 1
                    PE2[i] = dec
                    succs.append((tuple(P), tuple(C2), tuple(PH2), tuple(PE2)))
            elif PH[i] == 1:        # Compute
                if timing == 'compute': C[i] = PE[i][1]
                PH[i] = 2
                succs.append((tuple(P), tuple(C), tuple(PH), tuple(PE)))
            else:                   # Move
                mv, nc = PE[i]
                if timing == 'move': C[i] = nc
                if mv is not None:
                    q = P[i] + mv
                    if not (0 <= q.real < W and 0 <= q.imag < H):
                        raise RuntimeError('off grid %r' % (s,))
                    if q == P[1 - i]:
                        raise RuntimeError('collision %r' % (s,))
                    P[i] = q
                PH[i] = 0; PE[i] = None
                succs.append((tuple(P), tuple(C), tuple(PH), tuple(PE)))
            for t in succs:
                out.append((i, t))
                if t not in seen:
                    seen[t] = None; stack.append(t)
        edges[s] = out
    # max distance invariant
    maxd = max(abs((s[0][0] - s[0][1]).real) + abs((s[0][0] - s[0][1]).imag) for s in edges)
    # simultaneously enabled check: in any reachable state with both robots ready, at most one
    # has a non-null decision
    both = 0
    for s in edges:
        pos, cols, ph, pend = s
        en = [any(d != (None, cols[i]) for d in global_decisions(pos, cols, i, W, H)) for i in (0, 1)]
        if all(en): both += 1
    bad = []
    for x in range(W):
        for y in range(H):
            u = complex(x, y)
            if fair_cycle_avoiding(edges, u):
                bad.append(u)
    return len(edges), nondet, maxd, both, bad

def fair_cycle_avoiding(edges, u):
    ok = lambda s: s[0][0] != u and s[0][1] != u
    nodes = [s for s in edges if ok(s)]
    idx, low, on, st, cnt = {}, {}, set(), [], [0]
    for root in nodes:
        if root in idx: continue
        work = [(root, iter([t for _, t in edges[root] if ok(t)]))]
        idx[root] = low[root] = cnt[0]; cnt[0] += 1; st.append(root); on.add(root)
        while work:
            v, it = work[-1]
            w = next(it, None)
            if w is not None:
                if w not in idx:
                    idx[w] = low[w] = cnt[0]; cnt[0] += 1; st.append(w); on.add(w)
                    work.append((w, iter([t for _, t in edges[w] if ok(t)])))
                elif w in on:
                    low[v] = min(low[v], idx[w])
            else:
                work.pop()
                if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == idx[v]:
                    comp = set()
                    while True:
                        w = st.pop(); on.discard(w); comp.add(w)
                        if w == v: break
                    rob = {i for s in comp for i, t in edges[s] if t in comp}
                    if rob == {0, 1}:
                        return True
    return False

if __name__ == '__main__':
    timing = sys.argv[1]
    for spec in sys.argv[2:]:
        W, H = map(int, spec.split('x'))
        try:
            print(spec, timing, check(W, H, timing), flush=True)
        except RuntimeError as e:
            print(spec, timing, 'ERROR', str(e)[:150], flush=True)
