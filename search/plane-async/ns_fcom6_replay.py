"""Exhaustive event-level replay of NS-FCOM-6-color of [Masuzawa2026Disorientation] (Thm 10,
FCOM, colours I, C0, C1, C2, M, N; VD+FUD; rigid; full ASYNC) in OUR event model
(Assemble/PlaneEventModel.lean): Look, Compute (colour visible at once, target fixed), progress
events (robot seen mid-move), Arrive.  Unit `fixed`: robot i measures s_i * D for the physical
distance D, s_i constant.  The rules read the distance and the line to the other robot only, so
rotations/reflections do not matter: 1-D, exact Fractions.
kappa(x) = floor(log2(x)) mod 3 (exact for Fractions).
Rules: d = 0 -> (Keep, Stay); I -> (C_kappa, Stay); C_j: offset kappa - j mod 3: 0 -> (M, Midpoint),
1 -> (M, Other), 2 -> (N, Stay); M -> (Keep, Stay); N -> (M, Other).
Adversary: interleaving, up to PROG progress events per move (fractions FRACS of the remaining
segment).  Checks every SCC for a fair cycle through a non-gathered state, and every dead end.
"""
import sys
from fractions import Fraction as Fr
import alg5_replay as A  # tarjan

PROG = 1
CAP = 2000000
FRACS = [Fr(1, 2), Fr(1, 3)]

def flog2(x):
    """floor(log2 x) for a positive Fraction, exactly."""
    k = x.numerator.bit_length() - x.denominator.bit_length()
    while Fr(2) ** k > x: k -= 1
    while Fr(2) ** (k + 1) <= x: k += 1
    return k

def kappa(x): return flog2(x) % 3

def rule(own, oth, ocol, s):
    d = abs(oth - own)
    if d == 0: return None, own              # (Keep, Stay)
    if ocol == 'I': return ('C', kappa(s * d)), own
    if ocol == 'M': return None, own
    if ocol == 'N': return 'M', oth
    j = ocol[1]; off = (kappa(s * d) - j) % 3
    if off == 0: return 'M', (own + oth) / 2
    if off == 1: return 'M', oth
    return 'N', own

def succ(st, sc):
    pos, col, ph = st
    out = []
    for i in (0, 1):
        j = 1 - i; f = ph[i]
        if f[0] == 'idle':
            nph = list(ph); nph[i] = ('looked', pos[i], pos[j], col[j])
            out.append((('look', i), (pos, col, tuple(nph))))
        elif f[0] == 'looked':
            _, own, oth, oc = f
            nc, D = rule(own, oth, oc, sc[i])
            ncol = list(col)
            if nc is not None: ncol[i] = nc
            nph = list(ph); nph[i] = ('moving', D, 0)
            out.append((('compute', i), (pos, tuple(ncol), tuple(nph))))
        else:
            _, y, k = f
            npos = list(pos); npos[i] = y; nph = list(ph); nph[i] = ('idle',)
            out.append((('arrive', i), (tuple(npos), col, tuple(nph))))
            if k < PROG and y != pos[i]:
                for fr in FRACS:
                    npos = list(pos); npos[i] = pos[i] + fr * (y - pos[i])
                    nph = list(ph); nph[i] = ('moving', y, k + 1)
                    out.append((('progress', i), (tuple(npos), col, tuple(nph))))
    return out

def check(d0, sc):
    s0 = ((Fr(0), d0), ('I', 'I'), (('idle',), ('idle',)))
    idx = {s0: 0}; states = [s0]; adj = []; i = 0
    while i < len(states):
        es = []
        for e, t in succ(states[i], sc):
            if t not in idx: idx[t] = len(states); states.append(t)
            es.append((e, idx[t]))
        adj.append(es); i += 1
        if len(states) > CAP: return "CAP"
    comp = A.tarjan(len(states), adj)
    arr = {}
    for v, es in enumerate(adj):
        for e, w in es:
            if comp[w] == comp[v] and e[0] == 'arrive': arr.setdefault(comp[v], set()).add(e[1])
    for v, s in enumerate(states):
        if arr.get(comp[v]) == {0, 1} and s[0][0] != s[0][1]:
            return f'FAIR NON-GATHERING CYCLE through {s}'
    return f'{len(states)} states, OK'

if __name__ == '__main__':
    PROG = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    ds = [Fr(1), Fr(3), Fr(5, 7), Fr(12), Fr(1, 3)]
    scs = [Fr(1), Fr(3, 2), Fr(2), Fr(5, 2), Fr(3), Fr(4), Fr(6), Fr(7), Fr(1, 3)]
    bad = 0; n = 0
    for d0 in ds:
        for a in scs:
            for b in scs:
                r = check(d0, (a, b)); n += 1
                if 'OK' not in r: bad += 1; print(d0, a, b, r)
    print(f'{n} instances (d0, s0, s1), {bad} failures, PROG={PROG}')
