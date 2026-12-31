# Candidate mode invariant for the line phase of Nakai et al.'s Algorithm 4, team 3, checked on
# every state of many runs (random schedulers + bounded exhaustive search).  A run carries a
# record (mode, cycle endpoints P, Q, gathering point g) updated event by event (`upd`), and the
# invariant `inv(state, rec)` must hold after every event.  Prints the first violations.
# Usage: python3 nakai_line_inv.py runs depth
import sys, random
from fractions import Fraction as Fr
from collections import Counter
import nakai_replay as N
import nakai_dfs as D
S, M, E = N.S, N.M, N.E

def collinear(pos): return N.collinear(set(pos))
def seg(a, b, x): return N.on_seg(x, a, b)

def effects(st, i):
    pos, col, ph = st
    p = ph[i]
    if p[0] != 'looked': return None
    _, own, oc, sn = p
    return {N.alg(own, oc, sn, t) for t in (True, False)}

def ends(pos):
    pts = sorted(set(pos))
    if len(pts) == 1: return pts[0], pts[0]
    a = pts[0]; u = N.sub(pts[-1], a)
    pts.sort(key=lambda x: N.dot(N.sub(x, a), u))
    return pts[0], pts[-1]

def init_rec(st):
    pos, col, ph = st
    if not collinear(pos): return {'mode': 'TRI'}
    P, Q = ends(pos)
    k = len(set(pos))
    if k == 1: return {'mode': 'G', 'g': P}
    if k == 2: return {'mode': 'C1', 'P': P, 'Q': Q}
    return {'mode': 'A0', 'P': P, 'Q': Q}

# ---------------------------------------------------------------- the modes
def pend(st, i):
    """the pending effect of robot i: ('idle',), ('mv', y), or ('lk', set of (colour, target))"""
    pos, col, ph = st
    p = ph[i]
    if p[0] == 'idle': return ('idle',)
    if p[0] == 'moving': return ('mv', p[1])
    return ('lk', effects(st, i))

def stationary(st, i):
    pos, col, ph = st
    p = ph[i]
    return p[0] != 'moving' or p[1] == pos[i]

def epoints(st):
    pos, col, ph = st
    return {pos[i] for i in range(3) if col[i] == E}

def inv(st, r):
    pos, col, ph = st
    md = r['mode']
    if md == 'TRI': return None if not collinear(pos) else 'TRI but collinear'
    if not collinear(pos): return 'line mode but not collinear'
    if md == 'G':
        g = r['g']
        for i in range(3):
            if pos[i] != g: return 'G: robot off g'
            if ph[i][0] == 'moving' and ph[i][1] != g: return 'G: moving off g'
            ef = effects(st, i)
            if ef and any(d != g for _, d in ef): return 'G: pending move off g'
        return None
    if md == 'A0':   # three points, all S: the inner robot goes to its nearest endpoint
        P, Q = r['P'], r['Q']
        for i in range(3):
            if col[i] != S: return 'A0: colour'
            if ph[i][0] == 'moving':
                y = ph[i][1]
                if not (y == pos[i] or seg(pos[i], P, y) or seg(pos[i], Q, y)): return 'A0: move'
            ef = effects(st, i)
            if ef and any(w != S or d not in (pos[i], P, Q) for w, d in ef): return 'A0: pending %s' % ef
        return None
    if md == 'C1':   # stage 1 of a cycle on [P, Q]: S robots at P, Q; M robots on their way to m
        P, Q = r['P'], r['Q']; m = N.mid(P, Q)
        if S not in col: return 'C1: no S'
        if E in col: return 'C1: E present'
        for i in range(3):
            dirty = r.get('dirty', False)
            if col[i] == S:
                if pos[i] not in (P, Q): return 'C1: S off the ends'
                if not stationary(st, i): return 'C1: S moving'
                ef = effects(st, i)
                okS = [(M, m), (S, pos[i]), (E, pos[i])] + ([(M, pos[i]), (M, P), (M, Q)] if dirty else [])
                if ef and any((w, d) not in okS for w, d in ef):
                    return 'C1: S pending %s' % ef
            else:
                if not seg(P, Q, pos[i]): return 'C1: M off'
                if not dirty and not (seg(P, m, pos[i]) or seg(m, Q, pos[i])): return 'C1: M off'
                if ph[i][0] == 'moving':
                    y = ph[i][1]
                    if not (y == pos[i] or seg(pos[i], m, y) or (dirty and seg(P, Q, y))): return 'C1: M move'
                ef = effects(st, i)
                if ef and any((w, d) != (M, pos[i]) for w, d in ef): return 'C1: M pending %s' % ef
        return None
    if md == 'C2':   # stage 2: no S; M robots on their way to m or to an E point; E robots still
        P, Q = r['P'], r['Q']; m = N.mid(P, Q); Ep = epoints(st)
        if S in col: return 'C2: S present'
        for i in range(3):
            if not seg(P, Q, pos[i]): return 'C2: off segment'
            if col[i] == E:
                if not stationary(st, i): return 'C2: E moving'
                ef = effects(st, i)
                if ef and any((w, d) != (E, pos[i]) for w, d in ef): return 'C2: E pending %s' % ef
            else:
                if ph[i][0] == 'moving':
                    y = ph[i][1]
                    if not (y == pos[i] or seg(pos[i], m, y) or any(seg(pos[i], e, y) for e in Ep)
                            or (r.get('dirty') and seg(P, Q, y))):
                        return 'C2: M move'
                ef = effects(st, i)
                if ef and any(not ((w, d) in ((M, pos[i]), (E, pos[i])) or (w == M and d in Ep)) for w, d in ef):
                    return 'C2: M pending %s' % ef
        return None
    if md == 'GPa':  # a unique E point g; no E is written off g
        g = r['g']; Ep = epoints(st)
        if Ep != {g}: return 'GPa: E points %s' % Ep
        for i in range(3):
            if col[i] == E:
                if not stationary(st, i): return 'GPa: E moving'
            if col[i] == S and pos[i] != g: return 'GPa: S off g'
            ef = effects(st, i)
            if ef:
                for w, d in ef:
                    if w == E and pos[i] != g: return 'GPa: E written off g'
                    if col[i] == E and d != g: return 'GPa: E robot moves'
        return None
    if md == 'C3a':  # all E or S on two points; nobody moves; back to SS
        if M in col: return 'C3a: M present'
        if len(set(pos)) > 2: return 'C3a: three points'
        for i in range(3):
            if not stationary(st, i): return 'C3a: moving'
            ef = effects(st, i)
            if ef and any(d != pos[i] or w == M for w, d in ef): return 'C3a: pending %s' % ef
        return None
    if md == 'C3b':  # three points: endpoints L, R still; the inner robot goes to the midpoint
        L, R = r['P'], r['Q']; m = N.mid(L, R)
        if M in col or S in col: return 'C3b: colours'
        for i in range(3):
            if pos[i] in (L, R):
                if not stationary(st, i): return 'C3b: end moving'
                ef = effects(st, i)
                if ef and any(d != pos[i] or w == M for w, d in ef): return 'C3b: end pending %s' % ef
            else:
                if ph[i][0] == 'moving':
                    y = ph[i][1]
                    if not (y == pos[i] or seg(pos[i], m, y)): return 'C3b: inner move'
                ef = effects(st, i)
                if ef and any(w != E or d not in (pos[i], m) for w, d in ef): return 'C3b: inner pending %s' % ef
        return None
    if md == 'GPb':  # the middle g = midpoint of L, R holds E; the endpoint robots turn S, M, come
        L, R, g = r['P'], r['Q'], r['g']
        for i in range(3):
            if pos[i] == g:
                if col[i] == E and not stationary(st, i): return 'GPb: E moving'
            if col[i] == E and pos[i] != g:
                if not stationary(st, i): return 'GPb: end E moving'
            if col[i] == S and pos[i] not in (L, R): return 'GPb: S off the ends'
            if ph[i][0] == 'moving':
                y = ph[i][1]
                if not (y == pos[i] or seg(pos[i], g, y)): return 'GPb: move'
            ef = effects(st, i)
            if ef and any(not (d == pos[i] or d == g) for w, d in ef): return 'GPb: pending %s' % ef
        return None
    return 'unknown mode ' + md

# ---------------------------------------------------------------- the record update
def upd(st, r):
    pos, col, ph = st
    md = r['mode']
    k = len(set(pos))
    if md == 'TRI':
        if not collinear(pos): return r
        if k == 1: return {'mode': 'G', 'g': pos[0]} if settled(st, pos[0]) else {'mode': 'TRI1'}
        if k == 3: return {'mode': 'TRI3?'}
        P, Q = ends(pos)
        if S in col: return {'mode': 'C1', 'P': P, 'Q': Q, 'dirty': True}
        return {'mode': 'C2', 'P': P, 'Q': Q, 'dirty': True}
    if md in ('A0',) and k == 2:
        P, Q = ends(pos); return {'mode': 'C1', 'P': P, 'Q': Q}
    if md == 'C1':
        if E in col:
            return {'mode': 'GPa', 'g': pos[col.index(E)]}
        if S not in col: return dict(r, mode='C2')
    if md == 'C2':
        Ep = epoints(st)
        if M not in col:
            if k == 1 and settled(st, pos[0]): return {'mode': 'G', 'g': pos[0]}
            if k == 1: return r
            L, R = ends(pos)
            return {'mode': 'C3a' if k == 2 else 'C3b', 'P': L, 'Q': R}
        if len(Ep) == 1:
            g = next(iter(Ep))
            if all(pos[i] == g or not any(w == E for w, d in (effects(st, i) or ())) for i in range(3)):
                return {'mode': 'GPa', 'g': g}
    if md == 'C3a' and all(c == S for c in col) and k == 2:
        L, R = ends(pos); return {'mode': 'C1', 'P': L, 'Q': R}
    if md == 'C3b':
        L, R = r['P'], r['Q']
        if S in col: return {'mode': 'GPb', 'P': L, 'Q': R, 'g': N.mid(L, R)}
    if md in ('GPa', 'GPb', 'C3a') and k == 1 and settled(st, pos[0]): return {'mode': 'G', 'g': pos[0]}
    return r

def settled(st, g):
    pos, col, ph = st
    for i in range(3):
        if ph[i][0] == 'moving' and ph[i][1] != g: return False
        ef = effects(st, i)
        if ef and any(d != g for _, d in ef): return False
    return True

def step(st, e, rng):
    s = N.St(st[0], st[1]); s.ph = list(st[2])
    N.apply(s, e, rng)
    return (tuple(s.pos), tuple(s.col), tuple(s.ph))

def check_run(st0, rng, sched, T=3000):
    st = (tuple(st0), (S,)*3, (('idle',),)*3)
    r = init_rec(st); trace = []
    for t in range(T):
        v = inv(st, r)
        if v: return v, trace[-15:], st, r
        s = N.St(st[0], st[1]); s.ph = list(st[2])
        if N.quiescent(s): return None, None, None, None
        ev = N.events(s)
        e = rng.choice(ev) if not sched else sched(s, ev, rng)
        st = step(st, e, rng); trace.append(e)
        r = upd(st, r)
    return None, None, None, None

if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    rng = random.Random(1)
    F = Fr
    starts = [[(F(0), F(0)), (F(0), F(0)), (F(8), F(0))],
              [(F(0), F(0)), (F(1), F(0)), (F(8), F(0))],
              [(F(0), F(0)), (F(4), F(0)), (F(8), F(0))]]
    viol = Counter(); ex = {}
    for st in starts:
        for name, sc in N.SCHED.items():
            for rep in range(R):
                v, tr, s, r = check_run(st, rng, sc)
                if v:
                    key = v.split(':')[0] + ':' + v.split(':')[1][:25] if ':' in v else v
                    viol[key] += 1
                    ex.setdefault(key, (tr, s, r))
    print(dict(viol))
    for k, (tr, s, r) in list(ex.items())[:6]:
        print('==', k, r); print('  state', s[0], s[1]); print('  ph', [p if p[0] != 'looked' else ('looked', p[2]) for p in s[2]]); print('  last', tr)

def freeze(r): return tuple(sorted(r.items()))

def dfs_check(st0, depth):
    st = (tuple(st0), (S,)*3, (('idle',),)*3)
    r0 = init_rec(st)
    seen = {}; stack = [(st, r0, 0, ())]; bad = []
    while stack:
        x, r, dep, path = stack.pop()
        key = (x, freeze(r))
        if seen.get(key, -1) >= depth - dep: continue
        seen[key] = depth - dep
        v = inv(x, r)
        if v: bad.append((v, path[-12:], x, r)); break
        if dep == depth: continue
        for e, x2 in D.succ(x):
            stack.append((x2, upd(x2, r), dep + 1, path + (e,)))
    return bad, len(seen)

if __name__ == '__main__' and len(sys.argv) > 2:
    F = Fr
    for st in [[(F(0), F(0)), (F(0), F(0)), (F(8), F(0))], [(F(0), F(0)), (F(1), F(0)), (F(8), F(0))],
               [(F(0), F(0)), (F(4), F(0)), (F(8), F(0))], [(F(0), F(0)), (F(0), F(0)), (F(1), F(0))]]:
        b, n = dfs_check(st, int(sys.argv[2]))
        print('dfs', [tuple(map(str, p)) for p in st], n, 'BAD' if b else 'ok')
        for v, path, x, r in b: print('  ', v, r, path); print('   ', x[0], x[1])

def random_cover(n_starts, reps, seed, tri=False):
    rng = random.Random(seed); viol = Counter(); ex = {}
    for st in N.starts(3, rng, n_starts):
        if not tri and not N.collinear(set(st)): continue
        if tri and N.collinear(set(st)): continue
        for name, sc in N.SCHED.items():
            for rep in range(reps):
                v, tr, s, r = check_run(st, rng, sc)
                if v:
                    key = v[:40]; viol[key] += 1; ex.setdefault(key, (st, tr, s, r))
    return viol, ex

if __name__ == '__main__' and len(sys.argv) > 3:
    viol, ex = random_cover(int(sys.argv[3]), 3, 7, tri=(len(sys.argv) > 4))
    print('random', dict(viol))
    for k, (st, tr, s, r) in list(ex.items())[:5]:
        print('==', k, r); print('  start', st); print('  state', s[0], s[1])
        print('  ph', [p if p[0] != 'looked' else ('looked', p[2]) for p in s[2]]); print('  last', tr)
