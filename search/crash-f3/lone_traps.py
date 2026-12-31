"""Local trap check: one correct robot among at most M crashed robots (static), on the line.
Enumerates every placement of the crashed robots on nodes -W..W (multisets of colours) and every
colour of the correct robot at node 0, simulates the correct robot alone (the crashed robots never
act) and reports the placements in which it never stops (it cycles).  A robot that leaves the
window [-W-1, W+1] has an empty view (no rule) and stops.
usage: python lone_traps.py RULES [M=3] [W=3]"""
import sys, itertools
def load(fn):
    T = {}
    for line in open(fn):
        if line.startswith('#') or not line.strip(): continue
        L, X, S, R, nc, mv = line.split()[:6]
        ms = lambda s: () if s == '-' else tuple(sorted(int(ch) for ch in s))
        L, S, R = ms(L), ms(S), ms(R); X = int(X); nc = int(nc); mv = int(mv)
        if L > R: L, R, mv = R, L, -mv
        T[(X, S, L, R)] = (nc, mv)
    return T
def act(T, occ, p, c):
    own = tuple(sorted(occ.get(p, ())))
    l = tuple(sorted(occ.get(p - 1, ()))); r = tuple(sorted(occ.get(p + 1, ())))
    if l <= r: k, dA = (c, own, l, r), -1
    else: k, dA = (c, own, r, l), +1
    a = T.get(k)
    if a is None: return None
    nc, mv = a
    if mv != 0 and l == r: return 'sym'
    return nc, p + (0 if mv == 0 else (dA if mv == -1 else -dA))
def main():
    T = load(sys.argv[1]); M = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    W = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    nodes = list(range(-W, W + 1)); traps = []; total = 0
    for m in range(1, M + 1):
        for placement in itertools.combinations_with_replacement(nodes, m):
            for cols in itertools.product(range(3), repeat=m):
                occ = {}
                for p, c in zip(placement, cols): occ.setdefault(p, []).append(c)
                key = tuple(sorted((p, tuple(sorted(v))) for p, v in occ.items()))
                for c0 in range(3):
                    total += 1
                    p, c = 0, c0; seen = set()
                    while True:
                        if (p, c) in seen:
                            traps.append((key, c0)); break
                        seen.add((p, c))
                        a = act(T, occ, p, c)
                        if a is None or a == 'sym': break
                        if a == (c, p): break
                        c, p = a
    uniq = sorted(set(traps))
    print('configurations', total, 'traps', len(uniq))
    for t in uniq[:15]: print('  crashed', t[0], 'live colour', t[1], 'at 0')
main()
