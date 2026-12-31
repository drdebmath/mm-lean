"""Exhaustive event-level replay of Algorithm 5 of [Flocchini2016Constant]
(FCOM, three colours Start/Ready/Come, non-rigid ASYNC, delta known) in OUR event model
(Assemble/PlaneEventModel.lean): Look (snapshot), Compute (colour visible at once, target fixed),
progress events (robot seen mid-move), Arrive.  Unit `known`: all scales 1, delta = 1.
The algorithm reads only the distance and the direction to the other robot, so frames
(rotations/reflections) do not matter; positions stay on a line (1-D, exact Fractions).

Adversary choices discretised: non-rigid stop point (delta, the target, halfway between);
at most `PROG` progress events per move, each to a point given by the fractions in FRACS
of the remaining segment.  The state graph is explored exhaustively (cap MAXS) and every
strongly connected component is checked for a fair cycle (both robots arrive inside it)
through a non-gathered state: such a cycle is an infinite fair run that never gathers.
"""
from fractions import Fraction as Fr
import sys
sys.setrecursionlimit(1000000)
S, R, C = 'S', 'R', 'C'
DELTA = Fr(1)
FRACS = [Fr(1, 2)]
PROG = 1
MAXS = 400000

def alg5(own, oth, ocol):
    """returns (new colour, destination) in global coordinates (1-D)."""
    d = abs(oth - own)
    u = (oth - own) / d if d else 0
    if ocol == S:
        if d == 0: return C, own
        if d <= DELTA: return S, own - u * DELTA / 2
        if d > 2 * DELTA: return S, own + u * DELTA / 2
        return R, own
    if ocol == R:
        if DELTA < d <= 2 * DELTA: return C, (own + oth) / 2
        return C, own
    if d == 0: return C, own
    return R, oth

def stops(p, D):
    L = abs(D - p)
    if L <= DELTA: return [D]
    u = (D - p) / L
    return sorted({p + u * DELTA, D, p + u * (DELTA + L) / 2})

def succ(st):
    pos, col, ph = st
    out = []
    for i in (0, 1):
        j = 1 - i
        f = ph[i]
        if f[0] == 'idle':
            nph = list(ph); nph[i] = ('looked', pos[i], pos[j], col[j])
            out.append((('look', i), (pos, col, tuple(nph))))
        elif f[0] == 'looked':
            _, own, oth, oc = f
            nc, D = alg5(own, oth, oc)
            ncol = list(col); ncol[i] = nc
            for y in stops(own, D):
                nph = list(ph); nph[i] = ('moving', y, 0)
                out.append((('compute', i, y), (pos, tuple(ncol), tuple(nph))))
        else:
            _, y, k = f
            npos = list(pos); npos[i] = y
            nph = list(ph); nph[i] = ('idle',)
            out.append((('arrive', i), (tuple(npos), col, tuple(nph))))
            if k < PROG and y != pos[i]:
                for fr in FRACS:
                    q = pos[i] + fr * (y - pos[i])
                    npos = list(pos); npos[i] = q
                    nph = list(ph); nph[i] = ('moving', y, k + 1)
                    out.append((('progress', i, q), (tuple(npos), col, tuple(nph))))
    return out

def explore(d0):
    s0 = ((Fr(0), d0), (S, S), (('idle',), ('idle',)))
    idx = {s0: 0}; states = [s0]; edges = []
    stack = [s0]
    while stack:
        s = stack.pop()
        es = []
        for e, t in succ(s):
            if t not in idx:
                if len(states) >= MAXS: return None
                idx[t] = len(states); states.append(t); stack.append(t)
            es.append((e, idx[t]))
        edges.append((idx[s], es))
    adj = [None] * len(states)
    for a, es in edges: adj[a] = es
    return states, adj

def tarjan(n, adj):
    index = [-1] * n; low = [0] * n; onst = [False] * n; st = []; comp = [-1] * n
    c = 0; counter = 0
    for v0 in range(n):
        if index[v0] != -1: continue
        work = [(v0, 0)]
        index[v0] = low[v0] = counter; counter += 1; st.append(v0); onst[v0] = True
        while work:
            v, pi = work[-1]
            if pi < len(adj[v]):
                work[-1] = (v, pi + 1)
                w = adj[v][pi][1]
                if index[w] == -1:
                    index[w] = low[w] = counter; counter += 1; st.append(w); onst[w] = True
                    work.append((w, 0))
                elif onst[w]:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    while True:
                        w = st.pop(); onst[w] = False; comp[w] = c
                        if w == v: break
                    c += 1
    return comp

def gathered(s): return s[0][0] == s[0][1]

def check(d0):
    r = explore(d0)
    if r is None: return 'CAP', None
    states, adj = r
    comp = tarjan(len(states), adj)
    bad = None
    info = {}
    for v, es in enumerate(adj):
        for e, w in es:
            if comp[w] == comp[v] and e[0] == 'arrive':
                info.setdefault(comp[v], set()).add(e[1])
    for v in range(len(states)):
        cv = comp[v]
        if info.get(cv) == {0, 1} and not gathered(states[v]):
            bad = (v, cv); break
    return len(states), bad, states, adj, comp

if __name__ == '__main__':
    ds = [Fr(x, 4) for x in range(1, 17)] + [Fr(5), Fr(13, 2), Fr(7, 3), Fr(10, 7)]
    if len(sys.argv) > 1: ds = [Fr(a) for a in sys.argv[1:]]
    for d0 in ds:
        res = check(d0)
        if res[0] == 'CAP': print(d0, 'state cap reached'); continue
        n, bad = res[0], res[1]
        print(f'd0={d0}: {n} states,', 'NO fair non-gathering cycle' if bad is None else f'FAIR NON-GATHERING CYCLE at state {res[2][bad[0]]}')
