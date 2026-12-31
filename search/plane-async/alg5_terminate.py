"""Variant of alg5_replay with the source's `terminate` (line 20) honoured: a robot that computes
'Come, terminate' (it sees Come at distance 0) has no further events; fairness is required of the
robots that have not terminated.  Bad outcomes: a fair cycle of the live robots through a
non-gathered state, or a dead end (no live robot) that is not gathered."""
import sys
from fractions import Fraction as Fr
import alg5_replay as A

def succ(st):
    pos, col, ph, term = st
    out = []
    for e, (p2, c2, ph2) in A.succ((pos, col, ph)):
        i = e[1]
        if term[i]: continue
        t2 = term
        if e[0] == 'compute':
            _, own, oth, oc = ph[i]
            if oc == A.C and own == oth:
                t2 = tuple(True if k == i else term[k] for k in (0, 1))
        out.append((e, (p2, c2, ph2, t2)))
    return out

def check(d0):
    s0 = ((Fr(0), d0), (A.S, A.S), (('idle',), ('idle',)), (False, False))
    idx = {s0: 0}; states = [s0]; adj = []; stack = [s0]; todo = [s0]
    i = 0
    while i < len(states):
        s = states[i]; es = []
        for e, t in succ(s):
            if t not in idx:
                idx[t] = len(states); states.append(t)
            es.append((e, idx[t]))
        adj.append(es); i += 1
        if len(states) > A.MAXS: return 'CAP'
    comp = A.tarjan(len(states), adj)
    arr = {}
    for v, es in enumerate(adj):
        for e, w in es:
            if comp[w] == comp[v] and e[0] == 'arrive': arr.setdefault(comp[v], set()).add(e[1])
    for v, s in enumerate(states):
        live = {k for k in (0, 1) if not s[3][k]}
        # a terminated robot that is still moving finishes its move first: treat 'term' as effective after arrive
        if not adj[v] and s[0][0] != s[0][1]: return f'dead end not gathered: {s}'
        if live and arr.get(comp[v], set()) >= live and s[0][0] != s[0][1]:
            return f'fair non-gathering cycle through {s}'
    return f'{len(states)} states, OK'

if __name__ == '__main__':
    A.PROG = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    for d0 in [Fr(x, 4) for x in range(1, 17)] + [Fr(5), Fr(13, 2), Fr(7, 3), Fr(10, 7)]:
        print(d0, check(d0))
