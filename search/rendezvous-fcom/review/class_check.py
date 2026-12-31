"""Referee's independent checker for class-rule FCOM rendezvous algorithms (VD+FUD, rigid).
Does not import the authors' code.  1D (all destinations are S/H/O, on the line).
kappa_x(d) = floor(log2(d / u_x)) mod 3 computed exactly (u_x rational).
Events: LOOK (snapshot, rule fixed, absolute target), WRITE (light committed), STEP (advance a
fraction in FR of the remaining path, or finish).  Mode 'cm' restricts to CM-atomic ASYNC:
a robot may Look only if the peer is idle or has itself just Looked with nothing in between
(simultaneous Looks).  States normalised by translation, reflection, scaling by 8.
Bad = reachable SCC without rendezvous containing a LOOK of each robot."""
from fractions import Fraction as F
from collections import deque
import sys

def kappa(d, u):
    x = d / u; k = 0
    while x >= 2: x /= 2; k += 1
    while x < 1: x *= 2; k -= 1
    return k % 3

KEEP = None
def six():
    A = {}
    for k in range(3):
        A[('I', k)] = ('C%d' % k, 'S'); A[('M', k)] = (KEEP, 'S'); A[('N', k)] = ('M', 'O')
        for j in range(3):
            A[('C%d' % j, k)] = [('M', 'H'), ('M', 'O'), ('N', 'S')][(k - j) % 3]
    return A
def four():
    A = {}
    for k in range(3):
        A[('I', k)] = ('C%d' % k, 'O')
        for j in range(3):
            A[('C%d' % j, k)] = [('C%d' % ((j + 1) % 3), 'H'), (KEEP, 'O'), (KEEP, 'S')][(k - j) % 3]
    return A

def run(A, u, mode='full', FR=(F(1, 4), F(1, 2), F(3, 4), F(1)), DEN=2 ** 10, limit=400000):
    def norm(P, PH, C):
        o = P[0]
        vals = [P[1] - o] + [ph[2] - o for ph in PH if ph[0] != 'i']
        sg = 1
        for v in vals:
            if v != 0: sg = 1 if v > 0 else -1; break
        mx = max(abs(v) for v in vals); f = F(1)
        if mx:
            while mx * f >= 8: f /= 8
            while mx * f < 1: f *= 8
        g = sg * f
        # scaling by 8^k keeps every class (period 3 in log2)
        def tr(ph):
            if ph[0] == 'i': return ph
            return (ph[0], ph[1], (ph[2] - o) * g) + tuple(ph[3:])
        st = ((P[1] - o) * g, tr(PH[0]), tr(PH[1]), C[0], C[1])
        for v in [st[0]] + [ph[2] for ph in st[1:3] if ph[0] != 'i']:
            if v.denominator > DEN: return None
        return st
    def succ(st):
        P = [F(0), st[0]]; PH = [st[1], st[2]]; C = [st[3], st[4]]
        for x in (0, 1):
            y = 1 - x; ph = PH[x]
            def other_fresh_off():
                q = list(PH)
                if q[y][0] == 'c': q[y] = q[y][:3] + (False,)
                return q
            if ph[0] == 'i':
                if mode == 'cm' and not (PH[y][0] == 'i' or (PH[y][0] == 'c' and PH[y][3])):
                    continue
                d = abs(P[y] - P[x])
                if d == 0: upd, t = KEEP, P[x]
                else:
                    upd, ds = A[(C[y], kappa(d, u[x]))]
                    t = {'S': P[x], 'H': (P[x] + P[y]) / 2, 'O': P[y]}[ds]
                q = list(PH); q[x] = ('c', upd, t, True)
                yield ('L', x), norm(P, q, C)
            elif ph[0] == 'c':
                C2 = list(C)
                if ph[1] is not None: C2[x] = ph[1]
                q = other_fresh_off(); q[x] = ('i',) if ph[2] == P[x] else ('m', None, ph[2])
                yield ('W', x), norm(P, q, C2)
            else:
                t = ph[2]
                for f in FR:
                    P2 = list(P); P2[x] = P[x] + f * (t - P[x])
                    q = other_fresh_off(); q[x] = ('i',) if P2[x] == t else ph
                    yield ('M', x), norm(P2, q, C)
    def rdv(st):
        return st[0] == 0 and all(ph[0] == 'i' or ph[2] == 0 for ph in st[1:3])
    s0 = norm([F(0), F(1)], [('i',), ('i',)], ['I', 'I'])
    par = {s0: None}; q = deque([s0]); E = {}; cut = 0
    while q:
        s = q.popleft()
        if rdv(s): E[s] = []; continue
        out = []
        for lab, t in succ(s):
            if t is None: cut += 1; continue
            out.append((lab, t))
            if t not in par: par[t] = (s, lab); q.append(t)
        E[s] = out
        if len(par) > limit: break
    status = 'ok' if not q else 'limit'
    # Tarjan (iterative)
    idx = {}; low = {}; on = set(); stk = []; c = 0
    for v0 in E:
        if v0 in idx: continue
        work = [(v0, 0)]; idx[v0] = low[v0] = c; c += 1; stk.append(v0); on.add(v0)
        while work:
            v, i = work[-1]
            if i < len(E[v]):
                work[-1] = (v, i + 1); w = E[v][i][1]
                if w not in E: continue
                if w not in idx:
                    idx[w] = low[w] = c; c += 1; stk.append(w); on.add(w); work.append((w, 0))
                elif w in on: low[v] = min(low[v], idx[w])
            else:
                work.pop()
                if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == idx[v]:
                    comp = set()
                    while True:
                        w = stk.pop(); on.discard(w); comp.add(w)
                        if w == v: break
                    looks = {lab[1] for s in comp for lab, w in E[s] if w in comp and lab[0] == 'L'}
                    if looks == {0, 1}:
                        return 'bad', len(par), cut, (par, min(comp, key=lambda s: depth(par, s)))
    return status, len(par), cut, None

def depth(par, s):
    n = 0
    while par[s] is not None: s = par[s][0]; n += 1
    return n

def trace(par, s):
    out = []
    while par[s] is not None: out.append((par[s][1], s)); s = par[s][0]
    out.append((None, s)); return out[::-1]

if __name__ == '__main__':
    units = [(F(1), F(1)), (F(1), F(5, 4)), (F(1), F(3, 2)), (F(1), F(7, 4)), (F(1), F(5, 2)),
             (F(1), F(3)), (F(1), F(7, 2)), (F(5, 4), F(1))]
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    den = 2 ** int(sys.argv[2]) if len(sys.argv) > 2 else 2 ** 10
    for name, A in (('six', six()), ('four', four())):
        if which not in ('all', name): continue
        for mode in ('full', 'cm'):
            for u in units:
                r = run(A, u, mode, DEN=den, limit=150000)
                print(name, mode, 'u_s/u_r =', u[1] / u[0], r[0], 'states', r[1], 'cut', r[2]); sys.stdout.flush()
                if r[0] == 'bad' and len(sys.argv) > 3:
                    for lab, st in trace(*r[3]): print('   ', lab, st)
