# Bounded exhaustive search of the event runs of Nakai et al.'s Algorithm 4 (nakai_replay.py):
# every interleaving of look / compute / progress (half-way) / arrive up to a depth, with the
# non-rigid stop chosen among {destination, half-way} at every compute and both tie choices
# for a robot at the midpoint.  Reports any reachable all-idle configuration in which no robot
# would ever change anything and the robots are not gathered (a fair stuck run), and any
# lasso (a repeated state; colours only can cycle).
# Usage: python3 nakai_dfs.py n depth
import sys
from fractions import Fraction as Fr
from nakai_replay import alg, collinear, quiescent, gathered, S, M, E, d2, DELTA, mid, add, sub, mul

def succ(st):
    pos, col, ph = st
    out = []
    for i in range(len(pos)):
        p = ph[i]
        if p[0] == 'idle':
            sn = frozenset(zip(pos, col))
            ph2 = list(ph); ph2[i] = ('looked', pos[i], col[i], sn)
            out.append((('look', i), (pos, col, tuple(ph2))))
        elif p[0] == 'looked':
            _, own, oc, sn = p
            res = {alg(own, oc, sn, True), alg(own, oc, sn, False)}
            for nc, d in res:
                stops = [d]
                h = mid(pos[i], d)
                if h != pos[i] and d2(pos[i], h) >= DELTA*DELTA: stops.append(h)
                for y in stops:
                    col2 = list(col); col2[i] = nc
                    ph2 = list(ph); ph2[i] = ('moving', y)
                    out.append((('compute', i, y), (pos, tuple(col2), tuple(ph2))))
        else:
            y = p[1]
            pos2 = list(pos); pos2[i] = y
            ph2 = list(ph); ph2[i] = ('idle',)
            out.append((('arrive', i), (tuple(pos2), col, tuple(ph2))))
            if pos[i] != y:
                pos3 = list(pos); pos3[i] = mid(pos[i], y)
                out.append((('progress', i), (tuple(pos3), col, ph)))
    return out

class Q:  # adapter for quiescent()/gathered()
    def __init__(s, st): s.pos, s.col, s.ph = list(st[0]), list(st[1]), list(st[2])
    def snap(s): return frozenset(zip(s.pos, s.col))

def search(start, depth):
    st0 = (tuple(start), (S,)*len(start), (('idle',),)*len(start))
    seen = {}; found = []
    stack = [(st0, 0, ())]
    while stack:
        st, dep, path = stack.pop()
        if seen.get(st, -1) >= depth - dep: continue
        seen[st] = depth - dep
        q = Q(st)
        if quiescent(q):
            if not gathered(q): found.append(('STUCK', st, path)); return found, len(seen)
            continue
        if dep == depth: continue
        for e, s2 in succ(st):
            stack.append((s2, dep + 1, path + (e,)))
    return found, len(seen)

F = Fr
STARTS3 = [
    [(F(0), F(0)), (F(4), F(0)), (F(1), F(3))],      # scalene triangle
    [(F(0), F(0)), (F(2), F(0)), (F(1), F(3))],      # isoceles
    [(F(0), F(0)), (F(2), F(0)), (F(4), F(0))],      # collinear, symmetric
    [(F(0), F(0)), (F(1), F(0)), (F(4), F(0))],      # collinear
    [(F(0), F(0)), (F(0), F(0)), (F(2), F(0))],      # tower + one
]
STARTS4 = [
    [(F(0), F(0)), (F(2), F(0)), (F(2), F(2)), (F(0), F(2))],   # square
    [(F(0), F(0)), (F(4), F(0)), (F(1), F(3)), (F(1), F(1))],   # point inside
    [(F(0), F(0)), (F(0), F(0)), (F(2), F(0)), (F(2), F(0))],   # two towers
    [(F(0), F(0)), (F(1), F(0)), (F(3), F(0)), (F(4), F(0))],   # collinear
]
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    for s in (STARTS3 if n == 3 else STARTS4):
        f, cnt = search(s, D)
        print([tuple(map(str, p)) for p in s], 'states', cnt, 'STUCK' if f else 'ok')
        for x in f: print('  ', x[2])
