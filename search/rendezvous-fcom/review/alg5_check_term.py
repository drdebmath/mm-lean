"""Referee's independent model checker for FSVY16 Algorithm 5 (Thm 19), rigid ASYNC, delta = 1.

Written from scratch (does not import the authors' sim.py).
1D suffices: every destination of Algorithm 5 is lambda * (other's position), so with two robots
all positions stay on the initial line.  Frames (rotation/reflection) are irrelevant for the
same reason; the common unit is delta = 1.

ASYNC events per robot x:
  LOOK   (idle -> computed): snapshot of peer position & peer colour, rule fixed; target absolute.
  WRITE  (computed -> moving/idle): light update committed (end of Compute).
  STEP   (moving): advance to any grid point strictly between current position and target, or to target.
A peer may Look between any two of these events (stale snapshots, seen mid-move, seen after write
but before move).  Positions are multiples of 1/2^K; |coordinates| bounded.
A counterexample is a reachable SCC, free of rendezvous states, containing a LOOK of each robot.
"""
from fractions import Fraction as F
from collections import deque
import sys

S, R, C = 'Start', 'Ready', 'Come'
D = F(1)
TERM = True

def alg5(col, d):
    """returns (new_colour or None for keep, lam) ; dest = lam * other_relative."""
    if col == S:
        if d == 0: return (C, F(0))
        if d <= D: return (S, -D / (2 * d))
        if d > 2 * D: return (S, D / (2 * d))
        return (R, F(0))
    if col == R:
        if D < d <= 2 * D: return (C, F(1, 2))
        return (C, F(0))
    # Come
    if d == 0: return (C, 'T') if TERM else (C, F(0))
    return (R, F(1))

def norm(st):
    # st = (p0,p1,ph0,ph1,c0,c1); ph = ('i',) | ('c',col,t) | ('m',t)
    p0 = st[0]
    def sh(ph, s):
        if ph[0] in ('i','t'): return ph
        if ph[0] == 'c': return ('c', ph[1], s * (ph[2] - p0))
        return ('m', s * (ph[1] - p0))
    s = 1 if st[1] - p0 >= 0 else -1
    if st[1] == p0:
        # orient by first nonzero target
        for ph in (st[2], st[3]):
            if ph[0] not in ('i','t'):
                t = ph[-1] - p0
                if t != 0: s = 1 if t > 0 else -1; break
    return (F(0), s * (st[1] - p0), sh(st[2], s), sh(st[3], s), st[4], st[5])

def succ(st, K, B):
    P = [st[0], st[1]]; PH = [st[2], st[3]]; Cc = [st[4], st[5]]
    out = []
    g = F(1, 2 ** K)
    for x in (0, 1):
        y = 1 - x; ph = PH[x]
        if ph[0] == 't': continue
        if ph[0] == 'i':
            rel = P[y] - P[x]; d = abs(rel)
            col, lam = alg5(Cc[y], d)
            if lam == 'T':
                C2 = list(Cc); C2[x] = col
                PH2 = list(PH); PH2[x] = ('t',)
                out.append((('L', x), (P[0], P[1], PH2[0], PH2[1], C2[0], C2[1]))); continue
            t = P[x] + lam * rel
            PH2 = list(PH); PH2[x] = ('c', col, t)
            out.append((('L', x), (P[0], P[1], PH2[0], PH2[1], Cc[0], Cc[1])))
        elif ph[0] == 'c':
            C2 = list(Cc)
            if ph[1] is not None: C2[x] = ph[1]
            PH2 = list(PH); PH2[x] = ('i',) if ph[2] == P[x] else ('m', ph[2])
            out.append((('W', x), (P[0], P[1], PH2[0], PH2[1], C2[0], C2[1])))
        else:
            t = ph[1]; a = P[x]
            n = abs(t - a) / g
            stops = set()
            if n.denominator == 1 and n <= 64:
                for i in range(1, int(n) + 1): stops.add(a + (t - a) * i / n)
            else:
                for f in (F(1, 4), F(1, 2), F(3, 4), F(1)): stops.add(a + (t - a) * f)
            stops.add(t)
            for q in stops:
                P2 = list(P); P2[x] = q
                PH2 = list(PH); PH2[x] = ('i',) if q == t else ('m', t)
                out.append((('M', x), (P2[0], P2[1], PH2[0], PH2[1], Cc[0], Cc[1])))
    res = []
    for lab, s2 in out:
        n2 = norm(s2)
        vals = [n2[1]] + [ph[-1] for ph in (n2[2], n2[3]) if ph[0] not in ('i','t')]
        if any(abs(v) > B or (v / g).denominator != 1 for v in vals):
            res.append((lab, None)); continue
        res.append((lab, n2))
    return res

def rdv(st):
    if st[1] != 0: return False
    for ph in (st[2], st[3]):
        if ph[0] not in ('i','t') and ph[-1] != 0: return False
    return True

def explore(inits, K, B, limit=3_000_000):
    parent = {}
    q = deque()
    for s in inits:
        s = norm(s); parent[s] = None; q.append(s)
    edges = {}; cut = 0
    while q:
        s = q.popleft()
        if rdv(s): edges[s] = []; continue
        e = []
        for lab, t in succ(s, K, B):
            if t is None: cut += 1; continue
            e.append((lab, t))
            if t not in parent: parent[t] = (s, lab); q.append(t)
        edges[s] = e
        if len(parent) > limit: print('LIMIT'); break
    return parent, edges, cut

def sccs(edges):
    sys.setrecursionlimit(10000)
    index = {}; low = {}; on = set(); stk = []; out = []; c = [0]
    for v0 in edges:
        if v0 in index: continue
        work = [(v0, 0)]
        index[v0] = low[v0] = c[0]; c[0] += 1; stk.append(v0); on.add(v0)
        while work:
            v, i = work[-1]
            es = edges.get(v, [])
            if i < len(es):
                work[-1] = (v, i + 1)
                w = es[i][1]
                if w not in edges: continue
                if w not in index:
                    index[w] = low[w] = c[0]; c[0] += 1; stk.append(w); on.add(w); work.append((w, 0))
                elif w in on: low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work: u = work[-1][0]; low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    comp = []
                    while True:
                        w = stk.pop(); on.discard(w); comp.append(w)
                        if w == v: break
                    out.append(comp)
    return out

def trace(parent, s):
    path = []
    while parent[s] is not None:
        p, lab = parent[s]; path.append((lab, s)); s = p
    path.append((None, s)); return path[::-1]

if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    B = F(int(sys.argv[2])) if len(sys.argv) > 2 else F(5)
    g = F(1, 2 ** K)
    inits = []
    d = g
    while d <= 4:
        inits.append((F(0), d, ('i',), ('i',), S, S)); d += g
    parent, edges, cut = explore(inits, K, B)
    print('states', len(parent), 'cut transitions', cut)
    bad = None
    for comp in sccs(edges):
        cs = set(comp)
        looks = set()
        for v in comp:
            for lab, w in edges[v]:
                if w in cs and lab[0] == 'L': looks.add(lab[1])
        term = {x for x in (0,1) if all(v[2+x][0]=='t' for v in comp)}
        if looks | term == {0, 1}:
            bad = comp; break
    if bad is None:
        print('no fair non-rendezvous cycle')
    else:
        print('BAD SCC of size', len(bad))
        s = min(bad, key=lambda v: len(trace(parent, v)))
        for lab, st in trace(parent, s): print(lab, st)
        # print a cycle: BFS inside SCC from s back to s, through looks of both
        cs = set(bad)
        print('--- SCC sample states:')
        for v in bad[:12]: print(v)
