"""Finite abstraction of rigid ASYNC rendezvous of two FCOM robots (VD+FUD).

Algorithm class ("class-rules"): a robot that sees the other robot at positive
distance d (in its own fixed unit) with colour c applies the rule
    alg[(c, kappa)] = (upd, dest)
where kappa = floor(log2 d - a_x) mod m is its periodic distance class
(base 2, m classes; a_x is the robot's unknown unit, in log2 scale),
upd is a colour or KEEP (-1), and dest is S (stay), H (midpoint) or O (other).
At distance 0 the rule is (KEEP, S).

Adversary (an under-approximation of full ASYNC): it chooses the units a_r, a_s
from a finite list, and interleaves the events
    LOOK x   (snapshot: peer colour and peer position; rule is fixed now),
    WRITE x  (end of Compute: the light update becomes visible),
    MOVE x f (advance a fraction f in FRACS of the remaining path; f = 1 ends it).
A Look can happen at any time, so the peer may be seen before its write, after its
write and before its move, in the middle of its move, etc.  Intermediate positions
are restricted to the points reachable with FRACS, and states whose normalised
coordinates have a denominator above 2^K are not explored.

States are normalised by translation, reflection and scaling by 2^(m*j), which
leave every class unchanged.  A counterexample is a reachable strongly connected
set of non-rendezvous states with a Look of each robot on a cycle (a fair infinite
execution that never reaches rendezvous).
"""
from fractions import Fraction as Fr
import math, sys
from collections import deque

KEEP = -1
DESTS = ('S', 'H', 'O')


class Model:
    def __init__(self, m, K=8, fracs=(Fr(1, 2), Fr(1)), unit_pairs=None, init_colour=0):
        self.m = m
        self.K = K
        self.fracs = fracs
        self.init_colour = init_colour
        if unit_pairs is None:
            unit_pairs = [(0.31, A + phi) for A in range(m) for phi in (0.31, 0.77)]
        self.unit_pairs = unit_pairs
        self.scale = Fr(2) ** m

    def cls(self, a, d):
        v = math.log2(d) - a
        return int(math.floor(v)) % self.m

    # state: (pr, ps, (ph_r, upd_r, t_r), (ph_s, upd_s, t_s), cr, cs)
    # ph: 0 idle, 1 looked (upd, t pending), 2 moving to t
    def normalise(self, st):
        pr, ps, rr, rs, cr, cs = st
        vals = [ps - pr]
        tr = rr[2] - pr if rr[0] else None
        ts = rs[2] - pr if rs[0] else None
        if tr is not None: vals.append(tr)
        if ts is not None: vals.append(ts)
        sign = 1
        for v in vals:
            if v != 0:
                sign = 1 if v > 0 else -1
                break
        f = Fr(1)
        mx = max(abs(v) for v in vals)
        if mx != 0:
            while mx * f >= self.scale: f /= self.scale
            while mx * f < 1: f *= self.scale
        g = f * sign
        ps2 = (ps - pr) * g
        rr2 = (rr[0], rr[1], (rr[2] - pr) * g) if rr[0] else (0, None, None)
        rs2 = (rs[0], rs[1], (rs[2] - pr) * g) if rs[0] else (0, None, None)
        for v in (ps2, rr2[2], rs2[2]):
            if v is not None and v.denominator > (1 << self.K):
                return None
        return (Fr(0), ps2, rr2, rs2, cr, cs)

    def rendezvous(self, st):
        pr, ps, rr, rs, cr, cs = st
        if pr != ps: return False
        for (ph, u, t) in (rr, rs):
            if ph and t != pr: return False
        return True

    def succ(self, st, alg, units):
        """Yield (label, needed_key, next_state). label in ('L',x) for Looks.
        needed_key is (c,k) if the Look used a rule; if alg lacks the key, yield
        ('need', key) instead."""
        pr, ps, rr, rs, cr, cs = st
        P = [pr, ps]; R = [rr, rs]; C = [cr, cs]
        for x in (0, 1):
            y = 1 - x
            ph, u, t = R[x]
            if ph == 0:
                d = abs(P[y] - P[x])
                if d == 0:
                    key = None; rule = (KEEP, 'S')
                else:
                    key = (C[y], self.cls(units[x], float(d)))
                    if key not in alg:
                        yield ('need', key, None); continue
                    rule = alg[key]
                upd, dest = rule
                tgt = P[x] if dest == 'S' else (P[x] + P[y]) / 2 if dest == 'H' else P[y]
                R2 = list(R); R2[x] = (1, upd, tgt)
                yield (('L', x), key, self._mk(P, R2, C))
            elif ph == 1:
                C2 = list(C)
                if u != KEEP: C2[x] = u
                R2 = list(R)
                R2[x] = (0, None, None) if t == P[x] else (2, None, t)
                yield (('W', x), None, self._mk(P, R2, C2))
            else:
                for f in self.fracs:
                    P2 = list(P); P2[x] = P[x] + f * (t - P[x])
                    R2 = list(R)
                    R2[x] = (0, None, None) if P2[x] == t else (2, None, t)
                    yield (('M', x), None, self._mk(P2, R2, C))

    def _mk(self, P, R, C):
        return self.normalise((P[0], P[1], R[0], R[1], C[0], C[1]))

    def initial(self):
        c = self.init_colour
        return self.normalise((Fr(0), Fr(1), (0, None, None), (0, None, None), c, c))


def explore(model, alg, units, limit=400000):
    """Explore reachable graph. Returns ('need', key, path_rules) if an undefined
    rule is reached, ('bad', rules) for a counterexample, ('ok', nstates), or
    ('limit', n)."""
    s0 = model.initial()
    parent = {s0: None}
    edges = {}
    q = deque([s0])
    while q:
        s = q.popleft()
        if model.rendezvous(s):
            edges[s] = []
            continue
        out = []
        for lab, key, t in model.succ(s, alg, units):
            if lab == 'need':
                return ('need', key, path_rules(parent, s, alg))
            if t is None: continue
            out.append((lab, key, t))
            if t not in parent:
                parent[t] = (s, key)
                q.append(t)
        edges[s] = out
        if len(parent) > limit:
            break
    bad = find_bad_scc(model, edges)
    if bad is None:
        return ('ok' if not q else 'limit', len(parent))
    entry, cyc_keys = bad
    rules = path_rules(parent, entry, alg) | {(k, alg[k]) for k in cyc_keys}
    return ('bad', rules)


def path_rules(parent, s, alg):
    rules = set()
    while parent[s] is not None:
        p, key = parent[s]
        if key is not None: rules.add((key, alg[key]))
        s = p
    return rules


def find_bad_scc(model, edges):
    # iterative Tarjan
    index = {}; low = {}; onst = set(); st = []; idx = 0
    sccs = []
    for v0 in edges:
        if v0 in index: continue
        stack = [(v0, iter(edges[v0]))]
        index[v0] = low[v0] = idx; idx += 1; st.append(v0); onst.add(v0)
        while stack:
            v, it = stack[-1]
            adv = False
            for (lab, key, w) in it:
                if w not in edges: continue
                if w not in index:
                    index[w] = low[w] = idx; idx += 1; st.append(w); onst.add(w)
                    stack.append((w, iter(edges[w]))); adv = True; break
                elif w in onst:
                    low[v] = min(low[v], index[w])
            if adv: continue
            stack.pop()
            if stack:
                u = stack[-1][0]; low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = st.pop(); onst.discard(w); comp.append(w)
                    if w == v: break
                sccs.append(comp)
    for comp in sccs:
        cs = set(comp)
        if len(comp) == 1:
            v = comp[0]
            if not any(w == v for (_, _, w) in edges[v]): continue
        looks = {0: None, 1: None}
        for v in comp:
            for (lab, key, w) in edges[v]:
                if w in cs and lab[0] == 'L' and looks[lab[1]] is None:
                    looks[lab[1]] = (v, key, w)
        if looks[0] is None or looks[1] is None: continue
        # build a cycle through both look edges: e0 -> path -> e1 -> path -> e0
        rules = set()
        (a0, k0, b0), (a1, k1, b1) = looks[0], looks[1]
        alg_rules = set()
        for key in (k0, k1):
            if key is not None: alg_rules.add(key)
        p1 = bfs_path(edges, cs, b0, a1)
        p2 = bfs_path(edges, cs, b1, a0)
        keys = set(alg_rules) | p1 | p2
        return (a0, keys)
    return None


def bfs_path(edges, cs, src, dst):
    prev = {src: None}
    q = deque([src])
    while q:
        v = q.popleft()
        if v == dst: break
        for (lab, key, w) in edges[v]:
            if w in cs and w not in prev:
                prev[w] = (v, key); q.append(w)
    keys = set(); v = dst
    while prev[v] is not None:
        u, key = prev[v]
        if key is not None: keys.add(key)
        v = u
    return keys
