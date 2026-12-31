"""Checks the mode invariant of proof/gathering-fcom-alg2.md (Pre | Chase | HH | HS | G) on every
reachable state of the exact event replay of NS-FCOM-6-color (ns_fcom6_replay.succ)."""
import sys
from fractions import Fraction as Fr
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import ns_fcom6_replay as R

def null(f, i, sc):
    _, own, oth, oc = f
    return R.rule(own, oth, oc, sc[i])[1] == own

def C(k): return ('C', k % 3)

def modes(st, u, sc):
    pos, col, ph = st
    D = abs(u[1] - u[0]); m = (u[0] + u[1]) / 2
    kap = [R.kappa(sc[i] * D) for i in (0, 1)]
    dl = [(kap[0] - kap[1]) % 3, (kap[1] - kap[0]) % 3]
    out = []
    def quiet(b):
        a = 1 - b
        return R.rule(pos[b], pos[a], col[a], sc[b])[1] == pos[b]
    def nullph(i, p):
        f = ph[i]
        if pos[i] != p: return False
        if f[0] == 'idle': return True
        if f[0] == 'looked': return f[1] == p and null(f, i, sc)
        return f[1] == p
    # G
    for p in set(pos):
        if all(nullph(i, p) for i in (0, 1)): out.append('G')
    # Pre
    def allowed(i, c): return c == 'I' or c == C(kap[i]) or (c == 'N' and dl[i] == 2)
    ok = pos == u
    for i in (0, 1):
        o = 1 - i; f = ph[i]
        ok = ok and allowed(i, col[i])
        if f[0] == 'moving': ok = ok and f[1] == u[i]
        if f[0] == 'looked':
            ok = ok and f[1] == u[i] and f[2] == u[o] and allowed(o, f[3])
            ok = ok and (f[3] == 'I' or col[o] != 'I')
    if ok: out.append('Pre')
    # Chase(a, y)
    for a in (0, 1):
        b = 1 - a; y = pos[b]
        if not (nullph(b, y) and quiet(b)): continue
        f = ph[a]
        if f[0] == 'looked' and f[1] == pos[a]:
            nc, d = R.rule(f[1], f[2], f[3], sc[a])
            if nc == 'M' and d == y: out.append('Chase')
        if f[0] == 'moving' and f[1] == y and col[a] == 'M': out.append('Chase')
    # HH
    if kap[0] == kap[1]:
        ok = True
        for i in (0, 1):
            f = ph[i]
            pend = f[0] == 'looked' and pos[i] == u[i] and col[i] == C(kap[i]) and f[1] == u[i] \
                and R.rule(f[1], f[2], f[3], sc[i]) == ('M', m)
            mov = f[0] == 'moving' and f[1] == m and col[i] == 'M'
            at = nullph(i, m) and quiet(i)
            ok = ok and (pend or mov or at)
        if ok: out.append('HH')
    # HS(r)
    for r in (0, 1):
        s = 1 - r
        if dl[r] != 0: continue
        f = ph[s]
        sok = pos[s] == u[s] and col[s] == C(kap[s]) and nullph(s, u[s])
        if f[0] == 'looked':
            nc, _ = R.rule(f[1], f[2], f[3], sc[s])
            sok = sok and nc in (None, C(kap[s]))
        if col[r] != 'N': sok = sok and quiet(s)
        fr = ph[r]
        rok = (fr[0] == 'moving' and fr[1] == m and col[r] == 'M') or \
              (nullph(r, m) and col[r] in ('M', 'N') and quiet(r))
        if sok and rok: out.append('HS')
    return out

def explore(d0, sc):
    u = (Fr(0), d0)
    s0 = (u, ('I', 'I'), (('idle',), ('idle',)))
    seen = {s0}; todo = [s0]; bad = 0
    while todo:
        st = todo.pop()
        if not modes(st, u, sc):
            bad += 1
            if bad <= 3: print('NO MODE', d0, sc, st)
        for _, t in R.succ(st, sc):
            if t not in seen: seen.add(t); todo.append(t)
    return len(seen), bad

if __name__ == '__main__':
    R.PROG = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    tot = 0; badt = 0
    for d0 in [Fr(1), Fr(3, 2), Fr(5, 7), Fr(2), Fr(7, 3), Fr(1, 3)]:
        for s0 in [Fr(1), Fr(3, 2), Fr(2), Fr(5, 4), Fr(7, 2)]:
            for s1 in [Fr(1), Fr(3, 2), Fr(2), Fr(5, 4), Fr(7, 2)]:
                n, b = explore(d0, (s0, s1)); tot += n; badt += b
    print('states', tot, 'without mode', badt)
