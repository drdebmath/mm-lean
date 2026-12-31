"""Exhaustive event-level replay of Algorithm 2 of [Flocchini2016Constant] (FCOM, 12 colours,
rigid ASYNC, each robot its own fixed unit: local distance = s_i * D) in OUR event model.
TERM = True honours line 48 (`terminate`: the robot has no further events, fairness only for
live robots); TERM = False is our FCOM model (programs cycle for ever)."""
import sys
from fractions import Fraction as Fr
import alg5_replay as A

TERM = False; PROG = 1; CAP = 200000
FRACS = [Fr(1, 2)]

def alg2(own, oth, oc, s):
    D = abs(oth - own); d = s * D
    def to(lam): return own + lam * (oth - own)
    if oc == 'Test': return ('Me>=1' if d >= 1 else 'Me<1'), own, False
    if oc == 'Me>=1': return 'Appr', to(Fr(1, 2)), False
    if oc == 'Appr': return 'Test', own, False
    if oc == 'Me<1': return ('Me>=1' if d >= 1 else 'Both<1'), own, False
    if oc == 'Both<1':
        if d == 0: return 'Halted', own, False
        if d < 1: return 'MovAway', to(Fr(1, 2) - 1 / d), False
        return 'MovAway', own, False
    if oc == 'MovAway': return 'YouMoved', own, False
    if oc == 'YouMoved': return 'Coming', oth, False
    if oc == 'Coming': return 'Waiting', own, False
    if oc == 'Waiting':
        if d > 2: return 'Stay', oth, False
        if d == 2: return 'Both=2', own, False
        return 'Halted', own, False
    if oc == 'Both=2': return 'Stay', (to(Fr(1, 2)) if d == 2 else own), False
    if oc == 'Stay': return 'Halted', own, False
    if d == 0: return 'Halted', own, True
    return 'Stay', oth, False

def succ(st, sc):
    pos, col, ph, term = st
    out = []
    for i in (0, 1):
        if term[i]: continue
        j = 1 - i; f = ph[i]
        if f[0] == 'idle':
            nph = list(ph); nph[i] = ('looked', pos[i], pos[j], col[j])
            out.append((('look', i), (pos, col, tuple(nph), term)))
        elif f[0] == 'looked':
            _, own, oth, oc = f
            nc, y, t = alg2(own, oth, oc, sc[i])
            ncol = list(col); ncol[i] = nc
            nph = list(ph); nph[i] = ('moving', y, 0)
            nt = tuple(True if (k == i and t and TERM) else term[k] for k in (0, 1))
            out.append((('compute', i), (pos, tuple(ncol), tuple(nph), nt)))
        else:
            _, y, k = f
            npos = list(pos); npos[i] = y; nph = list(ph); nph[i] = ('idle',)
            out.append((('arrive', i), (tuple(npos), col, tuple(nph), term)))
            if k < PROG and y != pos[i]:
                for fr in FRACS:
                    npos = list(pos); npos[i] = pos[i] + fr * (y - pos[i])
                    nph = list(ph); nph[i] = ('moving', y, k + 1)
                    out.append((('progress', i), (tuple(npos), col, tuple(nph), term)))
    return out

def check(d0, sc):
    s0 = ((Fr(0), d0), ('Test', 'Test'), (('idle',), ('idle',)), (False, False))
    idx = {s0: 0}; states = [s0]; adj = []; i = 0
    while i < len(states):
        es = []
        for e, t in succ(states[i], sc):
            if t not in idx: idx[t] = len(states); states.append(t)
            es.append((e, idx[t]))
        adj.append(es); i += 1
        if len(states) > CAP: return 'CAP'
    comp = A.tarjan(len(states), adj)
    arr = {}
    for v, es in enumerate(adj):
        for e, w in es:
            if comp[w] == comp[v] and e[0] == 'arrive': arr.setdefault(comp[v], set()).add(e[1])
    for v, s in enumerate(states):
        live = {k for k in (0, 1) if not s[3][k]}
        if not adj[v] and s[0][0] != s[0][1]: return f'dead end not gathered {s}'
        if live and arr.get(comp[v], set()) >= live and s[0][0] != s[0][1]:
            return f'FAIR NON-GATHERING CYCLE through {s}'
    return f'{len(states)} states, OK'

if __name__ == '__main__':
    TERM = sys.argv[1] == 'term'
    ds = [Fr(1, 2), Fr(1), Fr(3), Fr(5, 7), Fr(5, 2)]
    scs = [Fr(1), Fr(3, 2), Fr(2), Fr(1, 3), Fr(3, 4)]
    bad = 0; n = 0
    for d in ds:
        for a in scs:
            for b in scs:
                r = check(d, (a, b)); n += 1
                if 'OK' not in r:
                    bad += 1
                    if bad <= 3: print(d, a, b, r[:220])
    print(f'TERM={TERM}: {n} instances, {bad} failures')
