"""Mode invariant of proof/gathering-fcom-alg5.md checked on the exact event replays of Algorithm 5
of [Flocchini2016Constant] with termination (alg5_terminate.succ; ghost: the band positions at the
first Come): every reachable state is in a mode (PIn, PAway, Band, HH, X, Y, G), and every transition
goes to an allowed mode.  Usage: python alg5_modes.py PROG d0 ...   (PROG = progress events per move)"""
import sys
sys.path.insert(0, 'search/plane-async')
from fractions import Fraction as Fr
import alg5_replay as A, alg5_terminate as T
S, R, C = 'S', 'R', 'C'
def gsucc(st):
    pos, col, ph, term, gh = st
    out = []
    for e, (p2, c2, ph2, t2) in T.succ((pos, col, ph, term)):
        g2 = gh
        if gh is None and e[0] == 'compute' and c2[e[1]] == C:
            g2 = pos
        out.append((e, (p2, c2, ph2, t2, g2)))
    return out
def reach(d0, prog=1):
    A.PROG = prog
    s0 = ((Fr(0), d0), (S, S), (('idle',), ('idle',)), (False, False), None)
    seen = {s0}; todo = [s0]; adj = {}
    while todo:
        s = todo.pop(); es = gsucc(s); adj[s] = es
        for e, t in es:
            if t not in seen: seen.add(t); todo.append(t)
    return seen, adj
def inI(x, g): return min(g) <= x <= max(g)
def check(d0, prog=1):
    st, adj = reach(d0, prog); bad = {}
    for s in st:
        pos, col, ph, term, g = s
        if g is None: continue
        m = (g[0] + g[1]) / 2
        def flag(k):
            bad.setdefault(k, s)
        if not all(c in (R, C) for c in col): flag('colours')
        for i in (0, 1):
            if not inI(pos[i], g): flag('pos')
            f = ph[i]
            if f[0] == 'moving' and not inI(f[1], g): flag('target')
            if f[0] == 'looked':
                _, own, oth, oc = f
                if not (inI(own, g) and inI(oth, g)): flag('snap')
                if oc == R and (own, oth) != (g[i], g[1-i]) and abs(own - oth) > 1: flag('Rfar')
                if oc == S: flag('Sseen')
    return len(st), bad
import sys
from fractions import Fraction as Fr
H = Fr(1, 2)
def btw(x, a, b): return min(a, b) <= x <= max(a, b)
def res(f):  # result of a looked snapshot: (colour, target, halts)
    _, own, oth, oc = f
    nc, D = A.alg5(own, oth, oc)
    return nc, D, (oc == C and own == oth)
def outw(i): return -1 if i == 0 else 1
def pend(s, i):
    pos, col, ph, term, g = s; f = ph[i]
    if f[0] == 'idle': return 0
    if f[0] == 'moving': return outw(i) * (f[1] - pos[i])
    _, own, oth, oc = f
    if oc != S: return None
    d = abs(oth - own)
    if d == 0: return None
    if d <= 1: return H
    if d > 2: return -H
    return 0
def Gm(s):
    pos, col, ph, term, g = s
    if pos[0] != pos[1]: return False
    p = pos[0]
    for i in (0, 1):
        f = ph[i]
        if f[0] == 'moving' and f[1] != p: return False
        if f[0] == 'looked' and (f[1] != p or res(f)[1] != p): return False
    return True
def Pmodes(s):
    pos, col, ph, term, g = s; out = []
    if col != (S, S) or any(term) or g is not None: return out
    D = pos[1] - pos[0]
    rs = [pend(s, i) for i in (0, 1)]
    if None in rs: return out
    for i in (0, 1):
        f = ph[i]
        if f[0] == 'looked':
            if f[1] != pos[i]: return out
            d = abs(f[2] - f[1])
            if 1 < d <= 2: return out   # band snapshot: Band mode
        if f[0] == 'moving' and abs(rs[i]) > H: return out
    F = D + sum(rs)
    if D > 1 and F > 1 and all(r <= 0 for r in rs): out.append('PIn')
    if D > 0 and F <= 2 and all(r >= 0 for r in rs): out.append('PAway')
    return out
def Band(s):
    pos, col, ph, term, g = s
    if g is not None or any(term) or any(c == C for c in col): return False
    D = pos[1] - pos[0]
    if not (1 < D <= 2): return False
    rs = []
    for i in (0, 1):
        f = ph[i]
        if f[0] == 'looked' and f[1] != pos[i]: return False
        if f[0] == 'looked' and f[3] == R:
            rs.append(0); continue
        if f[0] == 'looked' and f[3] == C: return False
        r = pend(s, i)
        if r is None: return False
        if f[0] == 'moving' and abs(r) > H: return False
        if col[i] == R and r != 0: return False
        if f[0] == 'moving' and r == 0 and f[1] != pos[i]: return False
        rs.append(r)
    F = D + sum(rs)
    if not (1 < F <= 2): return False
    nz = [i for i in (0, 1) if rs[i] != 0 or (ph[i][0] == 'looked' and ph[i][3] == S and not (1 < abs(ph[i][2]-ph[i][1]) <= 2))]
    if len(nz) > 1: return False
    for i in (0, 1):
        f = ph[i]
        if f[0] == 'looked' and f[3] == R:
            if f[2] != pos[1 - i] or nz: return False
    return True
def seg(g, i):
    m = (g[0] + g[1]) / 2; return (g[i], m)
def HH(s):
    pos, col, ph, term, g = s
    if g is None or any(term): return False
    m = (g[0] + g[1]) / 2
    cnm = []
    for i in (0, 1):
        f = ph[i]; o = 1 - i
        pendH = pos[i] == g[i] and col[i] == R and f == ('looked', g[i], g[o], R)
        mov = col[i] == C and f[0] == 'moving' and f[1] == m and btw(pos[i], *seg(g, i))
        atm = pos[i] == m and col[i] == C and (f[0] == 'idle' or (f[0] == 'moving' and f[1] == m) or
              (f[0] == 'looked' and f[1] == m and ((f[3] == R and btw(f[2], *g)) or (f[3] == C and btw(f[2], *seg(g, o)) and col[o] == C))))
        cnm.append(atm and f[0] == 'looked' and f[3] == C and f[2] != m)
        if not (pendH or mov or atm): return False
    return not (cnm[0] and cnm[1])
def X(s, B):
    pos, col, ph, term, g = s
    if g is None or any(term): return False
    m = (g[0] + g[1]) / 2; Aa = 1 - B
    f = ph[B]
    okB = col[B] == C and ((f[0] == 'moving' and f[1] == m and btw(pos[B], *seg(g, B))) or
          (pos[B] == m and (f[0] == 'idle' or (f[0] == 'moving' and f[1] == m) or
           (f[0] == 'looked' and f[1] == m and ((f[3] == R and btw(f[2], *g)) or (f[3] == C and f[2] == m))))))
    fb = f
    f = ph[Aa]
    okA = col[Aa] == R and btw(pos[Aa], *g) and (f[0] == 'idle' or (f[0] == 'moving' and btw(f[1], *g)) or
          (f[0] == 'looked' and f[1] == pos[Aa] and ((f[3] == S and 1 < abs(f[2] - f[1]) <= 2) or (f[3] == C and btw(f[2], *seg(g, B))))))
    xinv = True
    if fb[0] == 'looked' and fb[3] == C and f[0] == 'looked' and f[3] == C and f[2] == pos[Aa]:
        xinv = pos[Aa] == m
    return okB and okA and xinv
def Y(s, Aa, k):
    pos, col, ph, term, g = s
    if g is None or not term[Aa] or term[1 - Aa]: return False
    J = (g[0], g[1]); x = pos[Aa]; B = 1 - Aa
    if not (ph[Aa][0] == 'moving' and ph[Aa][1] == x and col[Aa] == C and btw(x, *J) and btw(pos[B], *J)): return False
    f = ph[B]
    return (f[0] == 'idle' or (f[0] == 'moving' and btw(f[1], *J)) or
            (f[0] == 'looked' and f[1] == pos[B] and
             ((f[3] == S and 1 < abs(f[2] - f[1]) <= 2) or
              (f[3] != S and btw(f[2], *J) and (not (f[3] == C and f[2] == f[1]) or pos[B] == x)))))
def modes(s):
    out = []
    if Gm(s): out.append('G')
    out += Pmodes(s)
    if Band(s): out.append('Band')
    if HH(s): out.append('HH')
    for B in (0, 1):
        if X(s, B): out.append('X%d' % B)
        if Y(s, B, 0): out.append('Y%d' % B)
    return out
def checkm(d0, prog=1):
    st, adj = reach(d0, prog); bad = []
    for s in st:
        if not modes(s): bad.append(s)
    return len(st), len(bad), bad[:3]
import sys
def fam(m): return m[0] if m[0] in 'XY' else m
ALLOW = {'PIn': {'PIn', 'Band', 'G'}, 'PAway': {'PAway', 'Band', 'G'}, 'Band': {'Band', 'HH', 'X'},
         'HH': {'HH', 'X', 'Y', 'G'}, 'X': {'X', 'Y', 'G'}, 'Y': {'Y', 'G'}, 'G': {'G'}}
def checkt(d0, prog):
    st, adj = reach(d0, prog); bad = []
    for s in st:
        ms = modes(s)
        for e, t in adj[s]:
            mt = {fam(x) for x in modes(t)}
            for m in ms:
                if not (mt & ALLOW[fam(m)]): bad.append((m, modes(t), s, e, t))
    return len(st), len(bad), bad[:2]
if __name__ == '__main__':
    prog = int(sys.argv[1])
    for d in sys.argv[2:]: print(d, checkt(Fr(d), prog))
